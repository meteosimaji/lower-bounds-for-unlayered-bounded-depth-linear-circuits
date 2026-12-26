import WireQuarterBlock
import WireOrbitEstimate

namespace FourierEndpoint.WireNetwork.PartialMatch

open LocalBlock Marked SupportLift

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J] {m n : ℕ} {b : ℝ}
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}

theorem QuarterLaw.tensor_peak (law : QuarterLaw K b)
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) (hm : 0 < m) :
    (((b + b⁻¹)^n)^2)^(18*m) ≤
      ((m:ℝ)+1)^((18*n+1)*3) * ((entries Q:ℝ) * entries A.transpose)^(18*m) := by
  obtain ⟨hx,hx'⟩ := law.bounds
  obtain ⟨i,hi,hi',hb⟩ := peak_window hx (9*(n*m)) (8*(n*m)) (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hx'
      (by positivity : (0:ℝ) ≤ 8*((n:ℝ)*m))])
  rw [show 2*(9*(n*m)) = 18*(n*m) by ring] at hb
  let e : Fin (18*m) × Fin n ≃ Fin (18*(n*m)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin]; ring)
  have hw := law.weighted_slice h e (i:=i) (by omega) (by omega)
  have he : 2 * (↑(18*(n*m)+1:ℕ):ℝ) ≤ ((m:ℝ)+1)^(18*n+1) := by
    rw [← mul_assoc]
    exact OrbitCover.overhead _ hm
  have hp : 0 < b := zero_lt_one.trans hx
  rw [← pow_mul,← pow_mul,show n*(2*(18*m)) = 18*(n*m)*2 by ring,
    pow_mul _ (18*(n*m)) 2]
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
  rw [mul_pow,pow_mul ((m:ℝ)+1)]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he 3) (by positivity))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [show 0 ≤ (↑(18*(n*m)+1:ℕ):ℝ)^3 by positivity]

theorem QuarterLaw.disjointness_product (law : QuarterLaw K b)
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    ((b + b⁻¹)^n)^2 ≤ (entries Q:ℝ) * entries A.transpose := by
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 18 ≠ 0)).mp
  apply Marked.remove_polynomial (by positivity) ((18*n+1)*3)
  intro m hm
  rw [← pow_mul,← pow_mul _ 18 m]
  exact law.tensor_peak h hm

theorem QuarterLaw.disjointness_total (law : QuarterLaw K b)
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    2 * (b + b⁻¹)^n ≤ (entries Q:ℝ) + entries A.transpose := by
  have he := law.disjointness_product h
  have hx := zero_lt_one.trans law.bounds.1
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
  nlinarith only [he,sq_nonneg ((entries Q:ℝ) - entries A.transpose)]

theorem quarter_product (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    ((quarterWeight + quarterWeight⁻¹)^n)^2 ≤ (entries Q:ℝ) * entries A.transpose :=
  (quarter_law K).disjointness_product h

theorem quarter_total (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    2 * (quarterWeight + quarterWeight⁻¹)^n ≤ (entries Q:ℝ) + entries A.transpose :=
  (quarter_law K).disjointness_total h

theorem quarter_superlinear : 2 < quarterWeight + quarterWeight⁻¹ := by
  have hx := quarter_bounds.1
  have hp := zero_lt_one.trans hx
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [add_mul,inv_mul_cancel₀ hp.ne']
  nlinarith only [sq_pos_of_pos (sub_pos.mpr hx)]

end FourierEndpoint.WireNetwork.PartialMatch
