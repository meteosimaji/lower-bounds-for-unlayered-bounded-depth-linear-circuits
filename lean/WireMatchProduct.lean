import WireMatchSquare
import WireTwoVolume
import WireLocalCross

namespace FourierEndpoint.WireNetwork.PartialMatch

open WeightedGraph LocalBlock Marked

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J] {n k : ℕ}

theorem match_product (hk : k ≤ n)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (h : ∀ x q, (Q*A) x q ≠ 0 ↔ aligns x q) :
    ((n.choose k : ℝ) * (2:ℝ)^n) ^ ((2 + Real.sqrt 2) / 2) ≤
      (entries Q : ℝ) * entries A * 2^n := by
  have h0 := match_square hk h
  have h1 := pow_le_pow_left₀ (by positivity) h0 2
  rw [← Real.rpow_mul_natCast (by positivity),mul_pow,Real.sq_sqrt (by positivity)] at h1
  rw [show (2 + Real.sqrt 2) / 4 * (↑(2:ℕ) : ℝ) = (2 + Real.sqrt 2) / 2 by push_cast; ring] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (Spectral.two_volume Q A) (by positivity))

theorem match_mean (hk : k ≤ n)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (h : ∀ x q, (Q*A) x q ≠ 0 ↔ aligns x q) :
    ((n.choose k : ℝ) * (2:ℝ)^n) ^ (Real.sqrt 2 / 2) ≤
      mean Q * mean A.transpose * 2^(n+k) := by
  have hm := match_product hk h
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hp : 0 < (n.choose k:ℝ) * (2:ℝ)^n := by positivity
  rw [show (2 + Real.sqrt 2) / 2 = Real.sqrt 2 / 2 + 1 by ring,
    Real.rpow_add hp,Real.rpow_one] at hm
  apply le_of_mul_le_mul_right _ hp
  refine hm.trans_eq ?_
  rw [mean, mean,entries_transpose,query_count,mask_colors]
  push_cast
  rw [pow_add]
  field_simp

end FourierEndpoint.WireNetwork.PartialMatch
