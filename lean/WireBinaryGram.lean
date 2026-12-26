import WireBinaryPower
import WireSubset

namespace FourierEndpoint.WireNetwork.BinaryPhase

open Finset Spectral

variable {K : Type} [Field K] {a : K} {d : ℕ}

def weights (n : ℕ) (a : K) (u : Fin n → ZMod 2) : K :=
  ∏ i, if u i = 0 then 1 else a-1

private theorem bit_gram (a : K) (x y : ZMod 2) :
    (∑ u : ZMod 2, (if u = 0 ∨ x ≠ 0 then (1 : K) else 0) *
      (if u = 0 then 1 else a-1) * (if u = 0 ∨ y ≠ 0 then 1 else 0)) =
      seed a x y := by
  have hu : (univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [hu, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have bits₂ (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases bits₂ x with rfl | rfl <;> rcases bits₂ y with rfl | rfl <;>
    simp [seed] <;> rfl

theorem subset_gram_power (n : ℕ) (a : K) :
    subsetMatrix n K * Matrix.diagonal (weights n a) * (subsetMatrix n K).transpose =
      power a n := by
  ext x y
  have entry (b c : Fin n → ZMod 2) : subsetMatrix n K b c =
      ∏ i, if c i = 0 ∨ b i ≠ 0 then 1 else 0 := by
    rw [Fintype.prod_boole, subsetMatrix, Matrix.of_apply]
    split <;> simp_all
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, entry, Matrix.of_apply,
    weights, power, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ZMod 2) (fun i u =>
    (if u = 0 ∨ x i ≠ 0 then (1 : K) else 0) * (if u = 0 then 1 else a-1) *
      (if u = 0 ∨ y i ≠ 0 then 1 else 0))]
  simp_rw [bit_gram]

theorem disjointness_gram_power (n : ℕ) (a : K) :
    disjointnessMatrix n K * Matrix.diagonal (weights n a) *
      (disjointnessMatrix n K).transpose =
      (power a n).submatrix (Equiv.addRight 1) (Equiv.addRight 1) := by
  have comp (x : ZMod 2) : x + 1 ≠ 0 ↔ x = 0 := by revert x; decide
  have h : disjointnessMatrix n K = (subsetMatrix n K).submatrix (Equiv.addRight 1) id := by
    ext x y
    simp [disjointnessMatrix, subsetMatrix, comp]
  rw [h, ← subset_gram_power]
  ext x y
  simp [Matrix.mul_apply]

variable [Infinite K]

theorem gram_power_price (ha : a ≠ 0) (ha' : a ≠ 1) (n : ℕ) (hd : 2 ≤ d)
    {M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K}
    (hm : M = subsetMatrix n K ∨ M = disjointnessMatrix n K) :
    Phi K d (M * Matrix.diagonal (weights n a) * M.transpose) = ((2:ℝ)^n)^exponent d := by
  rcases hm with rfl | rfl
  · rw [subset_gram_power, Phi_power ha ha' n hd]
  rw [disjointness_gram_power, Phi, price_submatrix]
  exact Phi_power ha ha' n hd

end FourierEndpoint.WireNetwork.BinaryPhase
