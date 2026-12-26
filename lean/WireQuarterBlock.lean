import WireQuarterMean
import WireSupportMasks

namespace FourierEndpoint.WireNetwork.PartialMatch

open LocalBlock Marked SupportLift

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J] {t a i j m n : ℕ} {b : ℝ}

theorem QuarterLaw.slice (law : QuarterLaw K b)
    (hi : 4*t ≤ i) (hj : t ≤ j) (ha : i+j+3*t ≤ a)
    {Q : Matrix (Slice a i) J K} {A : Matrix J (Slice a j) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) :
    (b^(3*t))^2 ≤ (↑(4*t+1:ℕ):ℝ) * (mean Q * mean A.transpose) := by
  obtain ⟨L,R,he,hm⟩ := slice_transport (show t ≤ 4*t by omega) hi hj (by omega) h
  exact (law.product he).trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem QuarterLaw.banded (law : QuarterLaw K b)
    (hi : 2*i ≤ a) (hi' : 4*a ≤ 11*i)
    {Q : Matrix (Slice a i) J K} {A : Matrix J (Slice a i) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) :
    (b^(a-2*i))^2 ≤ 4 * (↑(a+1:ℕ):ℝ) * (mean Q * mean A.transpose) := by
  let t := (a-2*i)/3
  obtain ⟨hl,hu⟩ := law.bounds
  have hw := law.slice (t:=t) (by omega) (by omega) (by omega) h
  have hs : b^2 ≤ 2 := by linarith
  have h2 : (b^2)^2 ≤ 4 := (pow_le_pow_left₀ (sq_nonneg _) hs 2).trans_eq (by norm_num)
  have h0 : 0 ≤ mean Q * mean A.transpose := mul_nonneg (mean_nonneg _) (mean_nonneg _)
  have hb : 0 < b := zero_lt_one.trans hl
  calc
    _ ≤ (b^(2 + 3*t))^2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hl.le (by omega)) _
    _ ≤ 4 * ((↑(4*t+1:ℕ):ℝ) * (mean Q * mean A.transpose)) := by
      rw [pow_add,mul_pow]
      exact mul_le_mul h2 hw (sq_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (by omega)) (by norm_num)) h0

theorem QuarterLaw.slice_product (law : QuarterLaw K b)
    (hi : 2*i ≤ a) (hi' : 4*a ≤ 11*i)
    {Q : Matrix (Slice a i) J K} {A : Matrix J (Slice a i) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) :
    ((a.choose i:ℝ) * b^(a-2*i))^2 ≤
      4 * (↑(a+1:ℕ):ℝ) * ((entries Q:ℝ) * entries A.transpose) := by
  have ht := law.banded hi hi' h
  have cc : Fintype.card (Slice a i) = a.choose i := by simp [Slice]
  have hp : (0:ℝ) < a.choose i := by exact_mod_cast Nat.choose_pos (show i ≤ a by omega)
  rw [mean,mean,cc,div_mul_div_comm,← sq,← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  rw [mul_pow,mul_comm]
  exact ht

theorem QuarterLaw.weighted_slice (law : QuarterLaw K b)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0)
    (e : Fin m × Fin n ≃ Fin a) (hi : 2*i ≤ a) (hi' : 4*a ≤ 11*i) :
    ((a.choose i:ℝ) * b^(a-2*i))^2 ≤
      4 * (↑(a+1:ℕ):ℝ) * ((entries Q:ℝ) * entries A.transpose)^m := by
  refine (law.slice_product hi hi' (masks_pair e h)).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast sum_masks_power e i Q
  · exact_mod_cast sum_masks_power e i A.transpose

end FourierEndpoint.WireNetwork.PartialMatch
