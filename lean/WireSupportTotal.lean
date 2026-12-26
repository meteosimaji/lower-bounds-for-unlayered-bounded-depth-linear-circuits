import WireSupportPeak
import WireSupportMasks
import WireOrbitBounds

open Finset

namespace FourierEndpoint.WireNetwork.SupportLift

open PartialMatch LocalBlock OrbitCover

variable {p r n m a i : ℕ} {K J : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype J] [ExpChar K p]

omit [DecidableEq K] [ExpChar K p] in
theorem length_pos (hc : Fintype.card K = p^r) : 0 < r*(p-1) := by
  have h : 1 < p^r := hc ▸ Fintype.one_lt_card
  have hr : 0 < r := by
    by_contra! he
    simp [show r = 0 by omega] at h
  have hp : 1 < p := by
    by_contra! he
    have := Nat.pow_le_pow_left he r
    simp only [one_pow] at this
    omega
  exact Nat.mul_pos hr (by omega)

theorem base_gt_two (l : ℕ) (hl : 0 < l) :
    2 < weight l + (weight l)⁻¹ := by
  have hx := (weight_bounds hl).1
  have hp := weight_pos l
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [add_mul,inv_mul_cancel₀ hp.ne']
  nlinarith only [sq_pos_of_pos (sub_pos.mpr hx)]

theorem weighted_slice (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0)
    (e : Fin m × Fin n ≃ Fin a) (hi : 2*i ≤ a) (hi' : a ≤ 3*i) :
    ((a.choose i:ℝ) * weight (r*(p-1))^(a-2*i))^2 ≤
      ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^m := by
  have hl := length_pos hc
  have h0 := disjoint_support_mean (show i+i ≤ a by omega) hp hc (masks_pair e h)
  have hs : disjointSize a i i = a-2*i := by unfold disjointSize; omega
  have cc : Fintype.card (Slice a i) = a.choose i := by simp [Slice]
  rw [hs,cc,← weight_power hl] at h0
  have h1 := sum_masks_power e i Q
  have h2 := sum_masks_power e i A.transpose
  have h3 := Nat.mul_le_mul h1 h2
  have h4 := Nat.cast_le (α:=ℝ) |>.mpr h3
  simp only [Nat.cast_mul,Nat.cast_pow] at h4
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) hl.ne').mp
  rw [mul_pow, mul_pow _ _ (r*(p-1)),sq (a.choose i : ℝ),mul_comm]
  refine h0.trans ?_
  rw [mul_pow _ _ m]
  exact pow_le_pow_left₀ (by positivity) h4 _

theorem tensor_peak (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) (hm : 0 < m) :
    (((weight (r*(p-1)) + (weight (r*(p-1)))⁻¹)^n)^2)^(6*m) ≤
      ((m:ℝ)+1)^((6*n+1)*2) *
        ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^(6*m) := by
  obtain ⟨hx,hx'⟩ := weight_bounds (length_pos hc)
  obtain ⟨i,hi,hi',hb⟩ := peak_in_band hx hx' (n*m)
  let e : Fin (6*m) × Fin n ≃ Fin (6*(n*m)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin]; ring)
  have hw := weighted_slice hp hc h e (i:=i) (by omega) (by omega)
  have he : (↑(6*(n*m)+1:ℕ):ℝ) ≤ ((m:ℝ)+1)^(6*n+1) := by
    rw [← mul_assoc]
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)) (overhead _ hm)
  have hp' := weight_pos (r*(p-1))
  rw [← pow_mul,← pow_mul,show n*(2*(6*m)) = 6*(n*m)*2 by ring,
    pow_mul _ (6*(n*m)) 2]
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
  rw [mul_pow, pow_mul ((m:ℝ)+1)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _) hw (sq_nonneg _) (by positivity)

theorem disjointness_product (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    ((weight (r*(p-1)) + (weight (r*(p-1)))⁻¹)^n)^2 ≤
      (↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)) := by
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 6 ≠ 0)).mp
  apply Marked.remove_polynomial (by positivity) ((6*n+1)*2)
  intro m hm
  rw [← pow_mul,← pow_mul _ 6 m]
  exact tensor_peak hp hc h hm

theorem disjointness_total (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    2 * (weight (r*(p-1)) + (weight (r*(p-1)))⁻¹)^n ≤
      (↑(∑ x, nnz (Q x)):ℝ) + ↑(∑ y, nnz (A.transpose y)) := by
  have he := disjointness_product hp hc h
  have hx := weight_pos (r*(p-1))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
  nlinarith only [he,sq_nonneg ((↑(∑ x, nnz (Q x)):ℝ) - ↑(∑ y, nnz (A.transpose y)))]

end FourierEndpoint.WireNetwork.SupportLift
