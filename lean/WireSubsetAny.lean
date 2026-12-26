import WireBinaryGram
import WireDegreeGramMain
import WireFieldExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace FourierEndpoint.WireNetwork

open Finset Marked Spectral BinaryPhase

variable {K L J V : Type} [Field K] [Field L] [Fintype J] [Fintype V] {d n : ℕ}

theorem BinaryPhase.map_boolean (f : K →+* L)
    {M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K}
    (h : M = subsetMatrix n K ∨ M = disjointnessMatrix n K) :
    M.map f = subsetMatrix n L ∨ M.map f = disjointnessMatrix n L := by
  rcases h with rfl | rfl
  · left
    ext x y
    simp [subsetMatrix]
  right
  ext x y
  simp [disjointnessMatrix]

theorem BinaryPhase.gram_price_extension (K : Type) [Field K]
    (hd : 2 ≤ d) {M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K}
    (h : M = subsetMatrix n K ∨ M = disjointnessMatrix n K) :
    ∃ z : (Fin n → ZMod 2) → AlgebraicClosure K,
      Phi (AlgebraicClosure K) d (M.map (algebraMap K (AlgebraicClosure K)) *
        Matrix.diagonal z * (M.map (algebraMap K (AlgebraicClosure K))).transpose) =
        ((2:ℝ)^n)^exponent d := by
  classical
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,1} : Finset (AlgebraicClosure K))
  simp at ha
  exact ⟨weights n a, gram_power_price ha.1 ha.2 n hd (map_boolean _ h)⟩

variable [DecidableEq K]

theorem Unleveled.boolean_lower (G : Unleveled K (Fin n → ZMod 2) (Fin n → ZMod 2) V)
    (hg : G.DepthAtMost d) {M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K}
    (hm : G.Computes M) (h : M = subsetMatrix n K ∨ M = disjointnessMatrix n K) :
    (d : ℝ) * ((2 : ℝ)^n)^exponent (2*d) - ((d : ℝ)-1) * 2^n ≤ (G.wires : ℝ) := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  have hd := hg.pos
  obtain ⟨z,hz⟩ := gram_price_extension K (d:=2*d) (by omega) h
  have b := ((G.normalize hg).mapField f).gram_lower z
  rw [Net.mapField_transfer,Net.mapField_wires,G.normalize_transfer hg hm,hz] at b
  refine le_trans ?_ (Nat.cast_le.mpr (G.normalize_wires hg))
  apply sub_le_iff_le_add.mpr
  simpa only [Fintype.card_fun, Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] using b

theorem Net.boolean_degree_volume (G : Net K J (Fin n → ZMod 2) V d)
    (A : Matrix J (Fin n → ZMod 2) K)
    (h : G.transfer univ * A = subsetMatrix n K ∨ G.transfer univ * A = disjointnessMatrix n K) :
    (((2:ℝ)^n)^exponent (2*d+1))^(2*d+1) ≤ (↑(∑ i, nnz (A.transpose i)^2) : ℝ) *
      ((↑(G.wires univ + (d-1) * 2^n) : ℝ) / d)^(2*d) := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  have hd := G.depth
  obtain ⟨z,hz⟩ := gram_price_extension K (d:=2*d+1) (by omega) h
  have b := (G.mapField f).degree_gram_volume (A.map f) z
  have he (i : Fin n → ZMod 2) : nnz ((A.map f).transpose i) = nnz (A.transpose i) :=
    nnz_mapField f (A.transpose i)
  rw [Net.mapField_transfer, Net.mapField_wires, ← Matrix.map_mul, hz] at b
  simpa only [he,Fintype.card_fun, Fintype.card_fin,ZMod.card] using b

namespace Spectral

variable {A : Matrix J (Fin n → ZMod 2) K} {Q : Matrix (Fin n → ZMod 2) J K} {u t : ℕ}

theorem boolean_degree_product (hm : Q * A = subsetMatrix n K ∨ Q * A = disjointnessMatrix n K)
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    ((2:ℝ)^n) ^ ((Real.sqrt 5 - 2) / 2) ≤ (u:ℝ)*t := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨z,hz⟩ := gram_price_extension K (d:=3) (by decide) hm
  have ht' (o : Fin n → ZMod 2) : nnz (Q.map f o) ≤ t :=
    (nnz_mapField f (Q o)).trans_le (ht o)
  have hu' (i : Fin n → ZMod 2) : nnz ((A.map f).transpose i) ≤ u :=
    (nnz_mapField f (A.transpose i)).trans_le (hu i)
  have h := degree_gram_bound (Q.map f) (A.map f) z ht' hu'
  rw [← Matrix.map_mul, hz] at h
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at h
  let N := (2:ℝ)^n
  have hN : 0 < N := by unfold N; positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < N * N^2)
  refine le_trans (le_of_eq ?_) h
  rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le]
  rw [show N * N^2 = N^3 by ring, ← Real.rpow_natCast, ← Real.rpow_add hN]
  congr 1
  norm_num [exponent]
  ring

theorem subset_degree_product_all (hm : Q * A = subsetMatrix n K)
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    ((2:ℝ)^n) ^ ((Real.sqrt 5 - 2) / 2) ≤ (u:ℝ)*t :=
  boolean_degree_product (.inl hm) ht hu

theorem disjointness_degree_product_all (hm : Q * A = disjointnessMatrix n K)
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    ((2:ℝ)^n) ^ ((Real.sqrt 5 - 2) / 2) ≤ (u:ℝ)*t :=
  boolean_degree_product (.inr hm) ht hu

end Spectral

end FourierEndpoint.WireNetwork
