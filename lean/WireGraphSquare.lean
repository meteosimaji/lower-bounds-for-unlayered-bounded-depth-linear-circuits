import WireGraphRectangle
import WireMain

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open scoped Classical

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

variable {K X Z C : Type} [Field K] [Fintype X] [Fintype Z] [Fintype C]

theorem square_value (M : Matrix X Z K) (hM : M ≠ 0) :
    (2 : ℝ) ^ (rectanglePrice (fourierPhasePrice (Spectral.canonicalPlane K)) M 1 1 /
      (1 + 1)) = Spectral.Phi K 2 M := by
  unfold Spectral.Phi
  rw [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
    ← Spectral.price_log _ 1 zero_le_one hM,
    mul_div_cancel_left₀ _ (by norm_num : (1 : ℝ) + 1 ≠ 0),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (Spectral.price_pos _ _ hM)]

theorem square_degrees (M : Matrix X Z K) (color : X → Z → C) (hc : Induced M color) :
    (∑ z, (degree M z : ℝ) ^ ((2 + Real.sqrt 2) / 4)) ≤
      Spectral.Phi K 2 M * Real.sqrt (Fintype.card C) *
      (Fintype.card Z : ℝ) ^ (1 - (2 + Real.sqrt 2) / 4) := by
  by_cases hM : M = 0
  · subst M
    have hp : (2 + Real.sqrt 2) / 4 ≠ 0 := by positivity
    simp [degree, Neighbors, Real.zero_rpow hp, Spectral.Phi, Spectral.price_zero]
  have h := degree_bound _ (Spectral.canonicalPlane_laws K) M hM color hc (w := 1) zero_le_one
  rw [square_value M hM, square_alpha, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at h
  exact h

theorem cancel_area {a b e p : ℝ} (ha : 0 < a) (h : e ≤ p * a ^ (1 - b)) :
    e / a * a ^ b ≤ p := by
  rw [Real.rpow_sub ha, Real.rpow_one, ← mul_div_assoc] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ ha]
  exact (le_div_iff₀ (by positivity)).mp h

variable [DecidableEq K]

theorem square_bound (M : Matrix X Z K) (color : X → Z → C) (hc : Induced M color) :
    (Marked.entries M : ℝ) / ↑(Fintype.card X * Fintype.card Z) *
      (↑(Fintype.card X * Fintype.card Z) : ℝ) ^ ((2 + Real.sqrt 2) / 4) ≤
      Spectral.Phi K 2 M * Real.sqrt (Fintype.card C) := by
  by_cases hM : M = 0
  · subst M
    simp [Marked.entries, nnz, nz, Spectral.Phi, Spectral.price_zero]
  obtain ⟨x, z, _⟩ : ∃ x z, M x z ≠ 0 := by
    by_contra! eq
    exact hM (Matrix.ext eq)
  let : Nonempty X := ⟨x⟩
  let : Nonempty Z := ⟨z⟩
  have h := area_bound _ (Spectral.canonicalPlane_laws K) M hM color hc (w := 1) zero_le_one
  rw [square_value M hM, square_alpha, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Nat.cast_sum, sum_degree, ← Nat.cast_mul] at h
  exact cancel_area (by positivity) h

end

end FourierEndpoint.WireNetwork.WeightedGraph
