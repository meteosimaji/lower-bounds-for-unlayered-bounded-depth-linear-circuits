"""Compile the closure of selected modules of OpenAI's Lean library with plain `lean`.

The upstream lakefile requires many unrelated packages. The wire lower bound needs
only part of the library, which imports Mathlib, FixedPointTheorems and Lemmata.
Each module is compiled once, in dependency order, against the LEAN_PATH of a
checkout that already holds the pinned Mathlib build (for example magic-square/).

Usage:
  python3 build_oai_closure.py --oai OAI_LEAN_DIR --fpt FPT_DIR --lemmata LEMMATA_LEAN_DIR \
      --base-path "$(cd magic-square && lake env printenv LEAN_PATH)" --out OUT --jobs 3 MODULE...

FPT_DIR and LEMMATA_LEAN_DIR must have the compatibility patches from OAI_LEAN/patches applied.
"""
import argparse, concurrent.futures as cf, os, re, subprocess, sys, time

ap = argparse.ArgumentParser()
ap.add_argument('--oai', required=True)
ap.add_argument('--fpt', required=True)
ap.add_argument('--lemmata', required=True)
ap.add_argument('--base-path', required=True)
ap.add_argument('--out', required=True)
ap.add_argument('--lean', default='lean')
ap.add_argument('--jobs', type=int, default=2)
ap.add_argument('modules', nargs='+')
a = ap.parse_args()
roots = {'OAI': a.oai, 'FixedPointTheorems': a.fpt, 'Lemmata': a.lemmata}
env = dict(os.environ, LEAN_PATH=a.base_path + ':' + a.out)

def source(m):
    return os.path.join(roots[m.split('.')[0]], *m.split('.')) + '.lean'

def olean(m):
    return os.path.join(a.out, *m.split('.')) + '.olean'

deps = {}
def visit(m):
    if m in deps:
        return
    deps[m] = []
    for line in open(source(m)):
        hit = re.match(r'\s*(?:public\s+)?import\s+(\S+)', line)
        if hit and hit.group(1).split('.')[0] in roots:
            deps[m].append(hit.group(1))
            visit(hit.group(1))
for m in a.modules:
    visit(m)

def build(m):
    os.makedirs(os.path.dirname(olean(m)), exist_ok=True)
    start = time.time()
    r = subprocess.run([a.lean, '--root=' + roots[m.split('.')[0]], '-o', olean(m), source(m)],
                       env=env, capture_output=True, text=True)
    return m, r.returncode, r.stdout[-3000:] + r.stderr[-3000:], time.time() - start

done = {m for m in deps if os.path.exists(olean(m))}
failed, running = set(), {}
print(len(deps), 'modules,', len(done), 'already built', flush=True)
with cf.ThreadPoolExecutor(a.jobs) as pool:
    while True:
        ready = [m for m in deps if m not in done | failed and m not in running
                 and all(d in done for d in deps[m])]
        for m in ready[:a.jobs - len(running)]:
            running[m] = pool.submit(build, m)
        if not running:
            break
        finished, _ = cf.wait(running.values(), return_when=cf.FIRST_COMPLETED)
        for f in finished:
            m, code, output, seconds = f.result()
            del running[m]
            if code == 0:
                done.add(m)
                print('ok %.0fs %s (%d/%d)' % (seconds, m, len(done), len(deps)), flush=True)
            else:
                failed.add(m)
                print('FAIL', m, output, flush=True)
print('built', len(done), 'failed', len(failed), flush=True)
sys.exit(1 if failed or len(done) < len(deps) else 0)
