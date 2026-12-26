import WireMatching
import WireSeparatorMain

namespace FourierEndpoint.WireNetwork

open Finset
open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K O I R J : Type} [Field K] {d e : ℕ}

namespace Spectral

private theorem local_scale {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : ∀ i, A i → K) {X Y : (∀ i, A i) → K}
    (h : ∀ x, X x = Y x * ∏ i, f i (x i)) :
    Crossing.IsRestriction X Y := by
  classical
  refine ⟨fun i b a => if a = b then f i b else 0, fun x => ?_⟩
  rw [h x]
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff, mul_ite]

theorem Phi_diagonal_mul_le [Fintype O] [Fintype I] [DecidableEq O]
    (hd : 2 ≤ d) (z : O → K) (M : Matrix O I K) :
    Phi K d (Matrix.diagonal z * M) ≤ Phi K d M := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨χ, hχ⟩ := exists_point _ (canonicalPlane_laws K) (show 0 < (d : ℝ)-1 by linarith)
  unfold Phi
  rw [← hχ, ← hχ]
  have hr : (phaseRaw (Matrix.diagonal z * M)).Restricts (phaseRaw M) := by
    let f : ∀ i, phaseLeg O I i → K := Fin.cases z (fun _ _ => 1)
    apply local_scale f
    intro x
    rw [phaseRaw_coeff, phaseRaw_coeff, Fin.prod_univ_four]
    change phaseEntry (Matrix.diagonal z * M) (x 0) (x 1) (x 2) (x 3) =
      phaseEntry M (x 0) (x 1) (x 2) (x 3) * (z (x 0) * 1 * 1 * 1)
    unfold phaseEntry
    split <;> simp [mul_comm]
    exact Matrix.diagonal_mul z M (x 0) (x 1)
  exact NNReal.coe_le_coe.mpr (χ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr))

theorem Phi_diagonal [Fintype O] [DecidableEq O] (hd : 2 ≤ d)
    (z : O → K) (hz : ∀ i, z i ≠ 0) : Phi K d (Matrix.diagonal z) = Fintype.card O := by
  apply le_antisymm
  · have h := Phi_diagonal_mul_le hd z (1 : Matrix O O K)
    rwa [Matrix.mul_one, Phi_identity d hd] at h
  · have h := Phi_diagonal_mul_le hd (fun i => (z i)⁻¹) (Matrix.diagonal z)
    have he : Matrix.diagonal (fun i => (z i)⁻¹) * Matrix.diagonal z = 1 := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [hz]
      · simp [hij]
    rwa [he, Phi_identity d hd] at h

end Spectral

open Spectral

theorem matching_transpose [Fintype R] (a : R ↪ O) (b : R ↪ I) :
    (matchingMatrix K a b).transpose = matchingMatrix K b a := by
  ext i o
  simp only [Matrix.transpose_apply, matchingMatrix, Matrix.of_apply]
  split_ifs <;> grind

theorem matching_diagonal_submatrix [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq R]
    (a : R ↪ O) (b : R ↪ I) (c : R ↪ J) (z : I → K) :
    (matchingMatrix K a b * Matrix.diagonal z * matchingMatrix K b c).submatrix a c =
      Matrix.diagonal (fun r => z (b r)) := by
  ext r s
  rw [Matrix.submatrix_apply, Matrix.mul_apply, sum_eq_single (b r)]
  · by_cases hrs : r = s
    · subst s
      simp [Matrix.mul_diagonal, matchingMatrix]
    · simp [Matrix.mul_diagonal, matchingMatrix, hrs]
  · intro i _ hi
    simp [Matrix.mul_diagonal, matchingMatrix, a.injective.eq_iff, Ne.symm hi]
  · simp

variable [Fintype I] [Fintype O] [DecidableEq I]

theorem matching_series_price [Fintype R] [Fintype J] (hd : 2 ≤ d)
    (a : R ↪ O) (b : R ↪ I) (c : R ↪ J) (z : I → K) (hb : ∀ r, z (b r) ≠ 0) :
    (Fintype.card R : ℝ) ≤ Phi K d (matchingMatrix K a b * Matrix.diagonal z * matchingMatrix K b c) := by
  classical
  have h := Phi_submatrix_le hd (matchingMatrix K a b * Matrix.diagonal z * matchingMatrix K b c) a c
  rwa [matching_diagonal_submatrix, Phi_diagonal hd _ hb] at h

variable [DecidableEq K]

omit [DecidableEq I] in
private theorem support_embedding (z : I → K) (r : ℕ) (hr : r ≤ nnz z) :
    ∃ b : Fin r ↪ I, ∀ j, z (b j) ≠ 0 := by
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥(nz z) by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hr)
  exact ⟨b.trans (Function.Embedding.subtype _), fun j => (mem_nz z _).mp (b j).property⟩

namespace Unleveled

theorem gram_error_iff (O : Type) [Fintype O] (hd : 0 < d) (z : I → K) (c : ℝ) :
    (∀ (V : Type) [Fintype V] (G : Unleveled K I O V), G.DepthAtMost d →
      ∀ M, G.Computes M →
        (d : ℝ) * Phi K (2*d) (M * Matrix.diagonal z * M.transpose) ≤ (G.wires : ℝ) + c) ↔
      ((d : ℝ) - 1) * ↑(min (Fintype.card O) (nnz z)) ≤ c := by
  constructor
  · intro bound
    let r := min (Fintype.card O) (nnz z)
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin r) ≤ Fintype.card O by rw [Fintype.card_fin]; exact min_le_left _ _)
    obtain ⟨b, hb⟩ := support_embedding z r (min_le_right _ _)
    let C := Net.directMatching K hd a b
    have strong := matching_series_price (d := 2*d) (by omega) a b a z hb
    rw [Fintype.card_fin] at strong
    have h := bound Empty C.forgetLevels C.forgetLevels_depth _ C.forgetLevels_computes
    rw [← C.wires_eq_forgetLevels] at h
    simp only [univ_eq_empty, C, Net.directMatching_transfer, Net.directMatching_wires,
      matching_transpose, Fintype.card_fin] at h
    change ((d : ℝ) - 1) * (r : ℝ) ≤ c
    linarith only [h, mul_le_mul_of_nonneg_left strong (Nat.cast_nonneg d)]
  · intro he V _ G hg M hm
    exact (G.gram_support_lower hg hm z).trans (add_le_add le_rfl he)

theorem series_error_iff (J O : Type) [Fintype J] [Fintype O]
    (hd : 0 < d) (he : 0 < e) (z : I → K) (c : ℝ) :
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : Unleveled K I O V) (F : Unleveled K J I W),
      G.DepthAtMost d → F.DepthAtMost e → ∀ M N, G.Computes M → F.Computes N →
        ((e : ℝ) + d) * Phi K (e+d) (M * Matrix.diagonal z * N) ≤
          (G.wires : ℝ) + F.wires + c) ↔
      ((e : ℝ) + d - 2) * ↑(min (min (Fintype.card J) (Fintype.card O)) (nnz z)) ≤ c := by
  constructor
  · intro bound
    let r := min (min (Fintype.card J) (Fintype.card O)) (nnz z)
    have hr : r ≤ min (Fintype.card J) (Fintype.card O) := min_le_left _ _
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin r) ≤ Fintype.card O by rw [Fintype.card_fin]; exact (le_min_iff.mp hr).2)
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin r) ≤ Fintype.card J by rw [Fintype.card_fin]; exact (le_min_iff.mp hr).1)
    obtain ⟨b, hb⟩ := support_embedding z r (min_le_right _ _)
    let C := Net.directMatching K hd a b
    let D := Net.directMatching K he b u
    have strong := matching_series_price (d := e+d) (by omega) a b u z hb
    rw [Fintype.card_fin] at strong
    have h := bound Empty Empty C.forgetLevels D.forgetLevels C.forgetLevels_depth
      D.forgetLevels_depth _ _ C.forgetLevels_computes D.forgetLevels_computes
    rw [← C.wires_eq_forgetLevels, ← D.wires_eq_forgetLevels] at h
    simp only [univ_eq_empty, C, D, Net.directMatching_transfer, Net.directMatching_wires,
      Fintype.card_fin] at h
    change ((e : ℝ) + d - 2) * (r : ℝ) ≤ c
    linarith only [h, mul_le_mul_of_nonneg_left strong (by positivity : 0 ≤ (e : ℝ) + d)]
  · intro hc V W _ _ G F hg hf M N hm hn
    exact (G.series_support_lower F hg hf hm hn z).trans (add_le_add le_rfl hc)

end Unleveled

end FourierEndpoint.WireNetwork
