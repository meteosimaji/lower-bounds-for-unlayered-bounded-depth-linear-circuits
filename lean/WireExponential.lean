import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FourierEndpoint.WireNetwork.Rounding

def scale : ℕ := 2^44 * 10^24

def iterateLower : ℕ → ℕ → ℕ
  | 0, s => s
  | k+1, s => iterateLower k (s*s/scale)

private theorem iterate_le (k s : ℕ) (x : ℝ) (hs : s ≤ (scale:ℝ) * Real.exp x) :
    (iterateLower k s : ℝ) ≤ (scale:ℝ) * Real.exp (2^k*x) := by
  induction k generalizing s x with
  | zero => simpa [iterateLower] using hs
  | succ k ih =>
    have hp : (0:ℝ) < scale := by norm_num [scale]
    rw [iterateLower, show (2:ℝ)^(k+1)*x = 2^k*(x+x) by ring]
    apply ih
    apply le_of_mul_le_mul_right _ hp
    have div : ((↑(s*s/scale) : ℝ) * scale) ≤ (s:ℝ)*s := by
      exact_mod_cast Nat.div_mul_le_self (s*s) scale
    rw [Real.exp_add]
    exact div.trans ((mul_self_le_mul_self (by positivity) hs).trans_eq (by ring))

private theorem exp_le_from_below (s : ℕ) (x : ℝ)
    (h : (s : ℝ) ≤ (scale:ℝ) * (x/2^44+1)) :
    (iterateLower 44 s : ℝ) ≤ (scale:ℝ) * Real.exp x := by
  have z := iterate_le 44 s (x/2^44)
    (h.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)))
  rwa [show (2:ℝ)^44 * (x/2^44) = x by ring] at z

theorem exp_interval {x : ℝ} {p q l u den : ℕ} (hlo : (p:ℝ) ≤ 10^10*x)
    (hhi : 10^10*x ≤ (q:ℝ)) (hq : q*10^14 ≤ scale)
    (hl : l*scale ≤ den*iterateLower 44 (scale+p*10^14))
    (hu : den*scale ≤ u*iterateLower 44 (scale-q*10^14)) :
    (l:ℝ) ≤ den*Real.exp x ∧ den*Real.exp x ≤ (u:ℝ) := by
  have hp : (0:ℝ) < scale := by norm_num [scale]
  constructor
  · have h := exp_le_from_below (scale+p*10^14) x (by
      push_cast
      norm_num [scale]
      linarith)
    apply le_of_mul_le_mul_right _ hp
    have t : (l:ℝ)*scale ≤ den*(iterateLower 44 (scale+p*10^14):ℝ) := by exact_mod_cast hl
    exact t.trans ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ den)).trans_eq (by ring))
  · have h := exp_le_from_below (scale-q*10^14) (-x) (by
      rw [Nat.cast_sub hq]
      push_cast
      norm_num [scale]
      linarith)
    have t : den*(scale:ℝ) ≤ (u:ℝ)*iterateLower 44 (scale-q*10^14) := by exact_mod_cast hu
    apply le_of_mul_le_mul_right _ (mul_pos hp (Real.exp_pos (-x)))
    calc
      _ = den*(scale:ℝ) := by rw [Real.exp_neg]; field_simp
      _ ≤ _ := t.trans ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ u)).trans_eq (by ring))

end FourierEndpoint.WireNetwork.Rounding
