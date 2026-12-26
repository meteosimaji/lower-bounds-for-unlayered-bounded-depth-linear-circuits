import WireGramMain

namespace FourierEndpoint.WireNetwork

open Finset

namespace Spectral

variable {K : Type} [Field K] {n : ℕ}

def subsetMatrix (n : ℕ) (K : Type) [Field K] :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K :=
  Matrix.of fun x y => if ∀ i, y i = 0 ∨ x i ≠ 0 then 1 else 0

def disjointnessMatrix (n : ℕ) (K : Type) [Field K] :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K :=
  Matrix.of fun x y => if ∀ i, y i = 0 ∨ x i = 0 then 1 else 0

def subsetWeight (n : ℕ) (K : Type) [Field K] (u : Fin n → ZMod 2) : K :=
  ∏ i, if u i = 0 then 1 else -2

private theorem subset_bit (x y : ZMod 2) :
    (∑ u : ZMod 2, (if u = 0 ∨ x ≠ 0 then (1 : K) else 0) *
      (if u = 0 then 1 else -2) * (if u = 0 ∨ y ≠ 0 then 1 else 0)) =
      (-1 : K) ^ (x * y).val := by
  have hu : (univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [hu, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have bits (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  rcases bits x with rfl | rfl <;> rcases bits y with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 by decide]
  ring

private theorem subset_sign (a : Fin n → ZMod 2) (s : Finset (Fin n)) :
    (∏ i ∈ s, (-1 : K) ^ (a i).val) = (-1 : K) ^ (∑ i ∈ s, a i).val := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem subset_gram (n : ℕ) (K : Type) [Field K] :
    subsetMatrix n K * Matrix.diagonal (subsetWeight n K) * (subsetMatrix n K).transpose =
      walshMatrix n K := by
  ext x y
  have entry (a b : Fin n → ZMod 2) : subsetMatrix n K a b =
      ∏ i, if b i = 0 ∨ a i ≠ 0 then 1 else 0 := by
    rw [Fintype.prod_boole, subsetMatrix, Matrix.of_apply]
    split <;> simp_all
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, entry, Matrix.of_apply,
    subsetWeight, walshMatrix, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ZMod 2) (fun i u =>
    (if u = 0 ∨ x i ≠ 0 then (1 : K) else 0) * (if u = 0 then 1 else -2) *
      (if u = 0 ∨ y i ≠ 0 then 1 else 0))]
  simp_rw [subset_bit]
  exact subset_sign (fun i => x i * y i) univ

theorem disjointness_gram (n : ℕ) (K : Type) [Field K] :
    disjointnessMatrix n K * Matrix.diagonal (subsetWeight n K) *
      (disjointnessMatrix n K).transpose =
      (walshMatrix n K).submatrix (Equiv.addRight 1) (Equiv.addRight 1) := by
  have comp (x : ZMod 2) : x + 1 ≠ 0 ↔ x = 0 := by revert x; decide
  have h : disjointnessMatrix n K = (subsetMatrix n K).submatrix (Equiv.addRight 1) id := by
    ext x y
    simp [disjointnessMatrix, subsetMatrix, comp]
  rw [h, ← subset_gram]
  ext x y
  simp [Matrix.mul_apply]

theorem Phi_subset_gram (h2 : (2 : K) ≠ 0) (n d : ℕ) (hd : 0 < d) :
    Phi K (2*d) (subsetMatrix n K * Matrix.diagonal (subsetWeight n K) *
      (subsetMatrix n K).transpose) = ((2 : ℝ)^n)^exponent (2*d) := by
  rw [subset_gram, Phi_walsh h2 n _ (by omega), Nat.cast_pow, Nat.cast_ofNat]

theorem Phi_disjointness_gram (h2 : (2 : K) ≠ 0) (n d : ℕ) (hd : 0 < d) :
    Phi K (2*d) (disjointnessMatrix n K * Matrix.diagonal (subsetWeight n K) *
      (disjointnessMatrix n K).transpose) = ((2 : ℝ)^n)^exponent (2*d) := by
  rw [disjointness_gram]
  unfold Phi
  rw [price_submatrix]
  exact (subset_gram n K) ▸ Phi_subset_gram h2 n d hd

end Spectral

open Spectral

namespace Unleveled

variable {K V : Type} [Field K] [DecidableEq K] [Fintype V] {n d : ℕ}
    (G : Unleveled K (Fin n → ZMod 2) (Fin n → ZMod 2) V)

theorem subset_lower (h2 : (2 : K) ≠ 0) (hg : G.DepthAtMost d)
    (hm : G.Computes (subsetMatrix n K)) :
    (d : ℝ) * ((2 : ℝ)^n)^exponent (2*d) - ((d : ℝ)-1) * 2^n ≤ (G.wires : ℝ) := by
  have h := G.gram_lower hg hm (subsetWeight n K)
  rw [Phi_subset_gram h2 n d hg.pos] at h
  apply sub_le_iff_le_add.mpr
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using h

theorem disjointness_lower (h2 : (2 : K) ≠ 0) (hg : G.DepthAtMost d)
    (hm : G.Computes (disjointnessMatrix n K)) :
    (d : ℝ) * ((2 : ℝ)^n)^exponent (2*d) - ((d : ℝ)-1) * 2^n ≤ (G.wires : ℝ) := by
  have h := G.gram_lower hg hm (subsetWeight n K)
  rw [Phi_disjointness_gram h2 n d hg.pos] at h
  apply sub_le_iff_le_add.mpr
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using h

end Unleveled

end FourierEndpoint.WireNetwork
