import WireTailAmplify

namespace FourierEndpoint.WireNetwork.SupportLift

open PartialMatch LocalBlock Marked

variable {p r n m : ℕ} {K J : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype J] [ExpChar K p]

theorem tail_peak (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) (hm : 0 < m) :
    (((tailWeight (r*(p-1)) + (tailWeight (r*(p-1)))⁻¹)^n)^2)^(18*m) ≤
      ((m:ℝ)+1)^((18*n+1)*2) * ((entries Q:ℝ) * entries A.transpose)^(18*m) := by
  obtain ⟨hx,hx'⟩ := tail_bounds (length_pos hc)
  obtain ⟨i,hi,hi',hb⟩ := peak_window hx (9*(n*m)) (8*(n*m)) (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hx'
      (by positivity : (0:ℝ) ≤ 8*((n:ℝ)*m))])
  rw [show 2*(9*(n*m)) = 18*(n*m) by ring] at hb
  let e : Fin (18*m) × Fin n ≃ Fin (18*(n*m)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin]; ring)
  have hw := tail_weighted_slice hp hc h e (i:=i) (by omega) (by omega)
  have he : (↑(18*(n*m)+1:ℕ):ℝ) ≤ ((m:ℝ)+1)^(18*n+1) := by
    rw [← mul_assoc]
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
      (OrbitCover.overhead _ hm)
  have hp' := tail_pos (r*(p-1))
  rw [← pow_mul,← pow_mul,show n*(2*(18*m)) = 18*(n*m)*2 by ring,
    pow_mul _ (18*(n*m)) 2]
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
  rw [mul_pow, pow_mul ((m:ℝ)+1)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _) hw (sq_nonneg _) (by positivity)

theorem tail_product (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    ((tailWeight (r*(p-1)) + (tailWeight (r*(p-1)))⁻¹)^n)^2 ≤
      (entries Q:ℝ) * entries A.transpose := by
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 18 ≠ 0)).mp
  apply Marked.remove_polynomial (by positivity) ((18*n+1)*2)
  intro m hm
  rw [← pow_mul,← pow_mul _ 18 m]
  exact tail_peak hp hc h hm

theorem tail_total (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    2 * (tailWeight (r*(p-1)) + (tailWeight (r*(p-1)))⁻¹)^n ≤
      (entries Q:ℝ) + entries A.transpose := by
  have he := tail_product hp hc h
  have hx := tail_pos (r*(p-1))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
  nlinarith only [he,sq_nonneg ((entries Q:ℝ) - entries A.transpose)]

theorem tail_improves {l : ℕ} (hl : 0 < l) :
    ternaryWeight l + (ternaryWeight l)⁻¹ < tailWeight l + (tailWeight l)⁻¹ := by
  have ht := ternary_pos l
  have hz := tail_pos l
  have h : ternaryWeight l < tailWeight l := by
    apply (pow_lt_pow_iff_left₀ ht.le hz.le (by decide : 99 ≠ 0)).mp
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hl.ne').mp
    have eq := tail_power hl 1
    rw [Nat.mul_one,Nat.mul_one] at eq
    rw [ternary_power hl,eq]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) gamma_range.1
  have h1 : 1 < ternaryWeight l * tailWeight l :=
    one_lt_mul_of_lt_of_le (ternary_bounds hl).1 (tail_bounds hl).1.le
  have h2 := mul_pos (sub_pos.mpr h) (sub_pos.mpr h1)
  field_simp
  linarith

theorem tail_base_gt_two {l : ℕ} (hl : 0 < l) :
    2 < tailWeight l + (tailWeight l)⁻¹ := by
  have hp := tail_pos l
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [add_mul,inv_mul_cancel₀ hp.ne']
  nlinarith only [sq_pos_of_pos (sub_pos.mpr (tail_bounds hl).1)]

end FourierEndpoint.WireNetwork.SupportLift
