import WireMatchColor
import WireGraphSquare

open Finset

namespace FourierEndpoint.WireNetwork.WeightedGraph

variable {K X Z C : Type} [Field K] [Fintype X] [Fintype Z] [Fintype C] [DecidableEq K]

theorem square_regular (M : Matrix X Z K) (color : X → Z → C) (hc : Induced M color)
    {d : ℕ} (hd : ∀ z, degree M z = d) :
    (Marked.entries M : ℝ) ^ ((2 + Real.sqrt 2) / 4) ≤
      Spectral.Phi K 2 M * Real.sqrt (Fintype.card C) := by
  let a : ℝ := (2 + Real.sqrt 2) / 4
  have h := square_degrees M color hc
  simp only [hd,sum_const,card_univ,nsmul_eq_mul] at h
  have he : Marked.entries M = Fintype.card Z * d := by
    simp only [← sum_degree,hd,sum_const,card_univ,smul_eq_mul]
  rw [he,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  by_cases hz : Fintype.card Z = 0
  · have ha : (2 + Real.sqrt 2) / 4 ≠ 0 := by positivity
    rw [hz,Nat.cast_zero,Real.zero_rpow ha,zero_mul]
    exact mul_nonneg (Spectral.price_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hp : 0 < (Fintype.card Z : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (1-a))
  dsimp [a]
  rw [mul_right_comm,← Real.rpow_add hp,show (2 + Real.sqrt 2) / 4 + (1 - (2 + Real.sqrt 2) / 4) = 1 by ring,Real.rpow_one]
  exact h

end FourierEndpoint.WireNetwork.WeightedGraph

namespace FourierEndpoint.WireNetwork.PartialMatch

open WeightedGraph

variable {K : Type} [Field K] {n k : ℕ} {M : Matrix (Bits n) (Query n k) K}

theorem match_square (hk : k ≤ n) (h : ∀ x q, M x q ≠ 0 ↔ aligns x q) :
    ((n.choose k : ℝ) * (2:ℝ)^n) ^ ((2 + Real.sqrt 2) / 4) ≤
      Spectral.Phi K 2 M * Real.sqrt (2^n) := by
  classical
  have he := square_regular M maskColor (match_induced h) (match_degree h)
  rw [match_edges hk h,mask_colors] at he
  push_cast at he
  exact he

end FourierEndpoint.WireNetwork.PartialMatch
