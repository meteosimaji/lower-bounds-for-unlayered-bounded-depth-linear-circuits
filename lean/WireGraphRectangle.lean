import WireGraphBound
import WireMarked

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open scoped Classical

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

variable {K X Z C : Type} [Field K] [Fintype X] [Fintype Z] [Fintype C]

omit [Fintype Z] in
theorem degree_pos {M : Matrix X Z K} {x : X} {z : Z} (h : M x z ≠ 0) : 0 < degree M z :=
  Fintype.card_pos_iff.mpr ⟨⟨x, h⟩⟩

variable [DecidableEq K]

theorem sum_degree (M : Matrix X Z K) :
    (∑ z, degree M z) = Marked.entries M := by
  have eq (z : Z) : degree M z = ∑ x, if M x z ≠ 0 then 1 else 0 := by
    unfold degree Neighbors
    rw [Fintype.card_subtype, card_filter]
  simp only [eq]
  rw [sum_comm]
  simp [Marked.entries, nnz, nz, card_filter]

theorem logarithmic_bound {e a c p w : ℝ} (he : 0 < e) (ha : 0 < a) (hc : 0 < c)
    (hw : 0 ≤ w) (h : e ≤ (2 : ℝ) ^ (p / (1 + w)) * c ^ (w / (1 + w)) * a ^ (1 - alpha w)) :
    tau w * Real.logb 2 a + (1 + w) * Real.logb 2 (e / a) - w * Real.logb 2 c ≤ p := by
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) he h
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos hc, Real.logb_rpow_eq_mul_logb_of_pos ha] at hl
  rw [Real.logb_div he.ne' ha.ne']
  unfold alpha at hl
  field_simp at hl
  linarith

theorem rectangle_bound (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    (M : Matrix X Z K) (hM : M ≠ 0) (color : X → Z → C) (hc : Induced M color)
    {w : ℝ} (hw : 0 ≤ w) :
    let area := (Fintype.card X : ℝ) * Fintype.card Z
    tau w * Real.logb 2 area + (1 + w) * Real.logb 2 (Marked.entries M / area) -
      w * Real.logb 2 (Fintype.card C) ≤ rectanglePrice (fourierPhasePrice P) M 1 w := by
  obtain ⟨x, z, edge⟩ : ∃ x z, M x z ≠ 0 := by
    by_contra! eq
    exact hM (Matrix.ext eq)
  let : Nonempty X := ⟨x⟩
  let : Nonempty Z := ⟨z⟩
  let : Nonempty C := ⟨color x z⟩
  have he : 0 < Marked.entries M := by
    rw [← sum_degree]
    exact lt_of_lt_of_le (degree_pos edge)
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ z))
  have h := area_bound P hP M hM color hc hw
  rw [← Nat.cast_sum, sum_degree] at h
  exact logarithmic_bound (by positivity) (by positivity) (by positivity) hw h

theorem equal_size_bound (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    (M : Matrix X Z K) (hM : M ≠ 0) (color : X → Z → C) (hc : Induced M color)
    (hsize : Fintype.card Z = Fintype.card X) {w : ℝ} (hw : 0 ≤ w) :
    let N := (Fintype.card X : ℝ)
    let m := Real.logb 2 N
    let h := -Real.logb 2 (Marked.entries M / N ^ 2)
    let c := Real.logb 2 (Fintype.card C / N)
    2 * m + m * (Real.sqrt (1 + w ^ 2) - 1) - (1 + w) * h - w * c ≤
      rectanglePrice (fourierPhasePrice P) M 1 w := by
  obtain ⟨x, z, _⟩ : ∃ x z, M x z ≠ 0 := by
    by_contra! eq
    exact hM (Matrix.ext eq)
  let : Nonempty X := ⟨x⟩
  let : Nonempty C := ⟨color x z⟩
  have h := rectangle_bound P hP M hM color hc hw
  dsimp only at h ⊢
  rw [hsize, ← sq, Real.logb_pow] at h
  rw [Real.logb_div (by positivity : (Fintype.card C : ℝ) ≠ 0) (by positivity)]
  unfold tau at h
  norm_num at h
  linarith

end

end FourierEndpoint.WireNetwork.WeightedGraph
