import WireDegreeGram
import WireSubset

namespace FourierEndpoint.WireNetwork

open Finset Marked Spectral

variable {K I O J L V W : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype J] [Fintype L] {d e n : ℕ}

namespace Net

variable [Fintype V] [Fintype W]

theorem sandwich_volume (G : Net K I O V d) (F : Net K L J W e) (B : Matrix I J K) :
    Phi K (e+d+1) (G.transfer univ * B * F.transfer univ) ^ (e+d+1) ≤ (entries B : ℝ) *
      ((↑(G.wires univ + F.wires univ +
        (e+d-2) * min (Fintype.card L) (Fintype.card O)) : ℝ) / ↑(e+d))^(e+d) := by
  have hd := G.depth
  have he := F.depth
  have h := G.price_sandwich F B _ (canonical_cap (d := e+(1+d)) K (by omega))
  rw [show e+d+1 = e+(1+d) by omega] at h ⊢
  exact h

theorem degree_gram_volume [DecidableEq I] (G : Net K J O V d) (A : Matrix J I K) (z : I → K) :
    Phi K (2*d+1) ((G.transfer univ * A) * Matrix.diagonal z * (G.transfer univ * A).transpose) ^
      (2*d+1) ≤ (↑(∑ i, nnz (A.transpose i)^2) : ℝ) *
        ((↑(G.wires univ + (d-1) * Fintype.card O) : ℝ) / d)^(2*d) := by
  have hd := G.depth
  have h := G.price_degree_gram A z _ (canonical_cap (d := d+(1+d)) K (by omega))
  rw [show 2*d+1 = d+(1+d) by omega] at h ⊢
  exact h

end Net

namespace Spectral

variable {A : Matrix J (Fin n → ZMod 2) K} {Q : Matrix (Fin n → ZMod 2) J K} {u t : ℕ}

theorem degree_gram_bound [DecidableEq I] (Q : Matrix O J K) (A : Matrix J I K) (z : I → K)
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    Phi K 3 ((Q * A) * Matrix.diagonal z * (Q * A).transpose) ^ 3 ≤
      (Fintype.card I : ℝ) * Fintype.card O ^ 2 * ((u:ℝ)*t)^2 :=
  Net.price_degree_bound Q A z _ (canonical_cap (d := 3) K (by decide)) ht hu

private theorem degree_arith (N p : ℝ) (hN : 0 < N) (hp : 0 ≤ p)
    (h : (N ^ exponent 3)^3 ≤ N * N^2 * p^2) :
    N ^ ((Real.sqrt 5 - 2) / 2) ≤ p := by
  have eq : exponent 3 * (3:ℝ) = (1 + Real.sqrt 5) := by norm_num [exponent]
  apply le_of_sq_le_sq _ hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < N * N^2)
  refine le_trans (le_of_eq ?_) h
  rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le]
  rw [show N * N^2 = N^3 by ring, ← Real.rpow_natCast, ← Real.rpow_add hN]
  congr 1
  push_cast
  linarith

theorem degree_product_of_gram
    (h : Phi K 3 ((Q * A) * Matrix.diagonal (subsetWeight n K) * (Q * A).transpose) =
      ((2:ℝ)^n)^exponent 3)
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    ((2:ℝ)^n) ^ ((Real.sqrt 5 - 2) / 2) ≤ (u:ℝ)*t := by
  apply degree_arith _ _ (by positivity) (by positivity)
  have bound := degree_gram_bound Q A (subsetWeight n K) ht hu
  simpa only [h, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using bound

theorem subset_degree_product (h2 : (2 : K) ≠ 0) (hm : Q * A = subsetMatrix n K)
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    ((2:ℝ)^n) ^ ((Real.sqrt 5 - 2) / 2) ≤ (u:ℝ)*t := by
  refine degree_product_of_gram ?_ ht hu
  rw [hm, subset_gram, Phi_walsh h2 n _ (by decide), Nat.cast_pow, Nat.cast_ofNat]

theorem disjointness_degree_product (h2 : (2 : K) ≠ 0) (hm : Q * A = disjointnessMatrix n K)
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    ((2:ℝ)^n) ^ ((Real.sqrt 5 - 2) / 2) ≤ (u:ℝ)*t := by
  refine degree_product_of_gram ?_ ht hu
  rw [hm, disjointness_gram]
  unfold Phi
  rw [price_submatrix]
  exact (Phi_walsh h2 n 3 (by decide)).trans (by rw [Nat.cast_pow,Nat.cast_ofNat])

end Spectral

end FourierEndpoint.WireNetwork
