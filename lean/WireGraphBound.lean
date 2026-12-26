import WireGraphValue

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

variable {K X Z C : Type} [Field K] [Fintype X] [Fintype Z] [Fintype C]

def degree (M : Matrix X Z K) (z : Z) : ℕ := Fintype.card (Neighbors M z)

theorem price_expansion {a b m w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    (2 : ℝ) ^ ((m + w * Real.logb 2 a + (1 + w - tau w) * Real.logb 2 b) / (1 + w)) =
      (2 : ℝ) ^ (m / (1 + w)) * a ^ (w / (1 + w)) * b ^ (1 - alpha w) := by
  have h : 1 + w ≠ 0 := by positivity
  have e :
      (m + w * Real.logb 2 a + (1 + w - tau w) * Real.logb 2 b) / (1 + w) =
        m / (1 + w) + Real.logb 2 a * (w / (1 + w)) + Real.logb 2 b * (1 - alpha w) := by
    unfold alpha
    field_simp
  rw [e, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    factor_pow ha, factor_pow hb]

theorem degree_bound (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    (M : Matrix X Z K) (hM : M ≠ 0) (color : X → Z → C) (hc : Induced M color)
    {w : ℝ} (hw : 0 ≤ w) :
    (∑ z, (degree M z : ℝ) ^ alpha w) ≤
      (2 : ℝ) ^ (rectanglePrice (fourierPhasePrice P) M 1 w / (1 + w)) *
      (Fintype.card C : ℝ) ^ (w / (1 + w)) * (Fintype.card Z : ℝ) ^ (1 - alpha w) := by
  obtain ⟨x, z, _⟩ : ∃ x z, M x z ≠ 0 := by
    by_contra! eq
    exact hM (Matrix.ext eq)
  let : Nonempty Z := ⟨z⟩
  let : Nonempty C := ⟨color x z⟩
  have hp : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨φ, ev⟩ := choose_point P hP hw
  refine ((ev.stars_lower M hP hw).trans (ev.upper hw (stars M))).trans ?_
  rw [← price_expansion hp hq hw]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (star_upper P M hM color hc hw) (by positivity))

omit [Fintype Z] in
theorem degree_le (M : Matrix X Z K) (z : Z) : degree M z ≤ Fintype.card X :=
  Fintype.card_le_of_injective (fun x : Neighbors M z => x.val) Subtype.val_injective

theorem lower_degree {x y a : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (ha : a ≤ 1) :
    x ≤ x ^ a * y ^ (1 - a) := by
  calc
    x = x ^ a * x ^ (1 - a) := by
      by_cases h : x = 0
      · by_cases ea : a = 1
        · simp [ea, h]
        · simp [h, Real.zero_rpow (sub_ne_zero.mpr (Ne.symm ea))]
      rw [← Real.rpow_add (lt_of_le_of_ne hx (Ne.symm h)), add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hy (sub_nonneg.mpr ha))
      (Real.rpow_nonneg hx a)

theorem density_step (M : Matrix X Z K) {w : ℝ} (hw : 0 ≤ w) :
    (∑ z, (degree M z : ℝ)) ≤
      (∑ z, (degree M z : ℝ) ^ alpha w) * (Fintype.card X : ℝ) ^ (1 - alpha w) := by
  rw [sum_mul]
  exact sum_le_sum fun z _ =>
    lower_degree (by positivity) (Nat.cast_le.mpr (degree_le M z)) (alpha_le hw)

theorem area_bound (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    (M : Matrix X Z K) (hM : M ≠ 0) (color : X → Z → C) (hc : Induced M color)
    {w : ℝ} (hw : 0 ≤ w) :
    (∑ z, (degree M z : ℝ)) ≤
      (2 : ℝ) ^ (rectanglePrice (fourierPhasePrice P) M 1 w / (1 + w)) *
      (Fintype.card C : ℝ) ^ (w / (1 + w)) *
      ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) ^ (1 - alpha w) := by
  have eq := mul_le_mul_of_nonneg_right (degree_bound P hP M hM color hc hw)
    (by positivity : 0 ≤ (Fintype.card X : ℝ) ^ (1 - alpha w))
  refine ((density_step M hw).trans eq).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (Fintype.card X : ℝ)) (by positivity)]
  ring

end

end FourierEndpoint.WireNetwork.WeightedGraph
