import WireWalshActive
import WireWalshRigidity
import WireExplicit

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

open Spectral

variable {K : Type} [Field K] {k d : ℕ}

theorem had_eq (n : ℕ) (K : Type) [Field K] : had n K = walshMatrix n K := by
  ext x y
  simp [had,signs,walshMatrix]

theorem walsh_bent_transfer (k : ℕ) :
    (bentGate k K).transfer univ = walshMatrix (k+k) K := by
  rw [bentGate_transfer,had_eq]

theorem walsh_four_direct (x y : Cube 2) :
    (bentGate 1 K).direct x y =
      if y = partner x then 2 * walshMatrix 2 K x y else 0 := by
  rw [four_corrections, had_eq]

variable [DecidableEq K]

theorem walsh_max_agreement (h2 : (2:K) ≠ 0) (k : ℕ) :
    IsGreatest {a | ∃ u v, a = agreement (walshMatrix (2*k) K) u v}
      ((4^k * (4^k + 2^k)) / 2) := by
  rw [two_mul,← had_eq]
  exact max_agreement h2 k

theorem walsh_rigidity_one (h2 : (2:K) ≠ 0) (k : ℕ) :
    IsLeast {s | ∃ A, A.rank ≤ 1 ∧ edits (walshMatrix (2*k) K) A = s}
      (((4^k)^2 - 4^k * 2^k) / 2) := by
  rw [two_mul,← had_eq]
  exact rigidity_one h2 k

theorem walsh_row_rigidity_one (h2 : (2:K) ≠ 0) (k : ℕ) :
    IsLeast {s | ∃ A, A.rank ≤ 1 ∧ ∀ x, nnz ((walshMatrix (2*k) K - A) x) ≤ s}
      ((4^k - 2^k) / 2) := by
  rw [two_mul,← had_eq]
  exact row_rigidity_one h2 k

theorem walsh_minimum_limited (h2 : (2:K) ≠ 0) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    IsLeast (limitedCosts (walshMatrix (2*k) K) d) (2 * 4^k + ((4^k)^2 - 4^k * 2^k) / 2) := by
  rw [two_mul,← had_eq]
  exact minimum_limited h2 hk hd

theorem walsh_four_upper (h2 : (2:K) ≠ 0) (hd : 2 ≤ d) :
    ∃ G : Unleveled K (Cube 2) (Cube 2) Unit, G.DepthAtMost d ∧
      G.Computes (walshMatrix 2 K) ∧ G.wires = 12 := by
  refine ⟨(bentGate 1 K).forgetLevels,bentGate_depth hd,?_,(four_rank_one h2).2.2⟩
  rw [← walsh_bent_transfer (K := K) 1]
  exact Net.forgetLevels_computes _

end FourierEndpoint.WireNetwork.RankOne
