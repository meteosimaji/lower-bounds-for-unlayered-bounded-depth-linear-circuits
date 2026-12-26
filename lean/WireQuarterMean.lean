import WireMatchProduct
import WireQuarterPeak
import WireMatchSlice

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open LocalBlock Marked

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J] {t a i j k m : ℕ}

theorem slice_mean (hk : k ≤ m) (hi : m ≤ i) (hj : k ≤ j) (ha : i+j+(m-k) ≤ a)
    {Q : Matrix (Slice a i) J K} {A : Matrix J (Slice a j) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) :
    ((m.choose k : ℝ) * (2:ℝ)^m) ^ (Real.sqrt 2 / 2) ≤
      mean Q * mean A.transpose * 2^(m+k) := by
  obtain ⟨L,R,he,hm⟩ := slice_transport hk hi hj ha h
  exact (match_mean hk he).trans (mul_le_mul_of_nonneg_right hm (by positivity))

structure QuarterLaw (F : Type) [Field F] [DecidableEq F] (b : ℝ) : Prop where
  bounds : 1 < b ∧ b^2 ≤ 5/4
  product : ∀ {J : Type} [Fintype J] {t : ℕ}
    {Q : Matrix (Bits (4*t)) J F} {A : Matrix J (Query (4*t) t) F},
    (∀ x q, (Q*A) x q ≠ 0 ↔ aligns x q) →
    (b^(3*t))^2 ≤ (↑(4*t+1:ℕ):ℝ) * (mean Q * mean A.transpose)

theorem quarter_mean
    {Q : Matrix (Bits (4*t)) J K} {A : Matrix J (Query (4*t) t) K}
    (h : ∀ x q, (Q*A) x q ≠ 0 ↔ aligns x q) :
    (quarterWeight^(3*t))^2 ≤ (↑(4*t+1:ℕ):ℝ) * (mean Q * mean A.transpose) := by
  rw [quarter_weight_pow,quarterFactor,div_pow,div_le_iff₀ (by positivity)]
  have hp := Real.sqrt_nonneg 2
  have he : Real.sqrt 2 / 2 ≤ 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hn : 1 ≤ (↑(4*t+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hz := Real.rpow_le_rpow (by positivity) (quarter_choose t)
    (show 0 ≤ Real.sqrt 2 / 2 by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hz
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm (Real.sqrt 2 / 2),
    Real.rpow_natCast_mul (by positivity)]
  refine hz.trans ?_
  rw [mul_assoc,show (32:ℝ)^t = 2^(4*t+t) by
    rw [show (32:ℝ) = 2^5 by norm_num,← pow_mul,show 5*t = 4*t+t by ring]]
  exact mul_le_mul (Real.rpow_le_self_of_one_le hn he) (match_mean (by omega) h)
    (by positivity) (by positivity)

theorem quarter_law (F : Type) [Field F] [DecidableEq F] : QuarterLaw F quarterWeight :=
  ⟨quarter_bounds,fun h => quarter_mean h⟩

end FourierEndpoint.WireNetwork.PartialMatch
