import WireCost
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Subadditive prices for matrices. A price and its outer-product bound
are hypotheses of the transfer theorems. No spectral result is assumed
in the construction of the decomposition. -/
namespace FourierEndpoint.WireNetwork

open Finset

variable {K I O V R : Type*} {d : ℕ}
  [DecidableEq K] [Fintype I] [Fintype O]
  [AddCommMonoidWithOne R] [PartialOrder R]

/-- A matrix price controlled by an integer test on the size of the
support rectangle and the proposed budget. -/
structure Priced [CommRing K] (φ : Matrix O I K → R) (test : ℕ → ℕ → Prop) : Prop where
  zero : φ 0 ≤ 0
  add : ∀ A B, φ (A+B) ≤ φ A + φ B
  outer : ∀ (col : O → K) (row : I → K) (b : ℕ), test (nnz col * nnz row) b →
    φ (Matrix.vecMulVec col row) ≤ (b : R)

/-- The usual rectangle price is at most the d-th root of the area. -/
def rootBound (d area b : ℕ) : Prop := area ≤ b^d

/-- The same price scaled by d / (d-1)^((d-1)/d). -/
def scaledBound (d area b : ℕ) : Prop :=
  d^d * area ≤ (d-1)^(d-1) * b^d

variable [IsOrderedAddMonoid R]

namespace Priced

variable [CommRing K] {φ : Matrix O I K → R} {test : ℕ → ℕ → Prop}
  (price : Priced φ test)
include price

omit [IsOrderedAddMonoid R] in
theorem at_piece (p : Piece K I O d) (b : ℕ) (ok : test (nnz p.col * nnz p.row) b) :
    φ p.matrix ≤ (b : R) :=
  price.outer p.col p.row b ok

theorem at_list (L : List (Piece K I O d)) (cost : Piece K I O d → ℕ)
    (ok : ∀ p, test (nnz p.col * nnz p.row) (cost p)) :
    φ (L.map Piece.matrix).sum ≤ ((L.map cost).sum : ℕ) := by
  induction L with
  | nil => simpa using price.zero
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact (price.add _ _).trans (add_le_add (price.at_piece _ _ (ok p)) ih)

/-- Group the direct wires into stars, one per nonempty output row. -/
theorem at_rows [Nontrivial K] (Z : Matrix O I K) (cost : ℕ → ℕ)
    (ok : ∀ n, test n (cost n)) :
    φ Z ≤ ((∑ i, cost (nnz (Z i)) : ℕ) : R) := by
  classical
  let e (i j : O) : K := if i = j then 1 else 0
  have card (i : O) : nnz (e i) = 1 := by
    have h : nz (e i) = {i} := by
      ext j
      simp [mem_nz,e,eq_comm]
    rw [nnz,h,card_singleton]
  have split : (∑ i, Matrix.vecMulVec (e i) (Z i)) = Z := by
    ext o j
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply,e]
  conv_lhs => rw [← split]
  induction (univ : Finset O) using Finset.induction_on with
  | empty => simpa using price.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,Nat.cast_add]
    apply (price.add _ _).trans
    exact add_le_add (price.outer _ _ _ (by rw [card,one_mul]; exact ok _)) ih

end Priced

section Rank

variable [Field K]

omit [DecidableEq K] [Fintype O] in
private theorem rank_add (A B : Matrix O I K) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem Piece.rank_le_minor (p : Piece K I O d) : p.matrix.rank ≤ p.minor := by
  by_cases h : p.minor = 0
  · rw [p.matrix_zero h,Matrix.rank_zero,h]
  exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_iff_ne_zero.mpr h)

theorem rank_le_minors (L : List (Piece K I O d)) :
    (L.map Piece.matrix).sum.rank ≤ (L.map Piece.minor).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (rank_add _ _).trans (Nat.add_le_add p.rank_le_minor ih)

end Rank

namespace Net

variable [DecidableEq V]

section Base

variable [Field K] (G : Net K I O V d) (U : Finset V)
  {φ : Matrix O I K → R} [ZeroLEOneClass R] [CharZero R]

/-- Only the non-direct contribution. The large degrees pay for its price
and the small degrees pay for its rank. -/
theorem residual (price : Priced φ (rootBound d)) :
    φ (G.transfer U - G.direct) + ((G.transfer U - G.direct).rank : R) ≤ (G.inside U : R) := by
  obtain ⟨L,_,bill,mat⟩ := G.decompose U
  rw [← mat,add_sub_cancel_right,← bill]
  have eq : (L.map Piece.cost).sum =
      (L.map Piece.major).sum + (L.map Piece.minor).sum :=
    List.sum_map_add
  rw [eq,Nat.cast_add]
  exact add_le_add (price.at_list L Piece.major (fun p => p.area_major G.depth))
    (Nat.cast_le.mpr (rank_le_minors L))

/-- A depth-d network pays the price of its transfer, with no dependence
on the number of degree profiles or a conversion to adjacent layers. -/
theorem price_rank_le (price : Priced φ (rootBound d)) :
    φ (G.transfer U) + ((G.transfer U - G.direct).rank : R) ≤ (G.wires U : R) := by
  have direct : φ G.direct ≤ (G.bypass : R) :=
    price.at_rows G.direct id (fun _ => Nat.le_pow G.depth)
  have h := price.add G.direct (G.transfer U - G.direct)
  rw [add_sub_cancel] at h
  rw [wires,Nat.cast_add]
  exact (add_le_add_left h _).trans (by
    rw [add_assoc]
    exact add_le_add direct (G.residual U price))

theorem price_le (price : Priced φ (rootBound d)) :
    φ (G.transfer U) ≤ (G.wires U : R) :=
  (le_add_of_nonneg_right (by rw [← Nat.cast_zero]; exact Nat.cast_le.mpr (Nat.zero_le _))).trans (G.price_rank_le U price)

end Base

section Scaled

variable [CommRing K] (G : Net K I O V d) (U : Finset V) {φ : Matrix O I K → R}

/-- For the scaled price, charge the sum of both degrees at every step. -/
theorem scaled_residual (hd : 2 ≤ d) (price : Priced φ (scaledBound d)) :
    φ (G.transfer U - G.direct) ≤ (G.inside U : R) := by
  obtain ⟨L,_,bill,mat⟩ := G.decompose U
  rw [← mat,add_sub_cancel_right,← bill]
  exact price.at_list L Piece.cost (fun p => p.area_scaled hd)

def directRows : ℕ :=
  (univ.filter fun i => nnz (G.direct i) ≠ 0).card

/-- A direct row with t nonzero entries can pay t+1 for its star.
Empty rows require no charge. -/
theorem scaled_le [Nontrivial K] (hd : 2 ≤ d) (price : Priced φ (scaledBound d)) :
    φ (G.transfer U) ≤ ((G.wires U + G.directRows : ℕ) : R) := by
  have direct : φ G.direct ≤ ((G.bypass + G.directRows : ℕ) : R) := by
    rw [bypass,directRows,card_filter,← sum_add_distrib]
    apply price.at_rows G.direct (fun n => n + if n ≠ 0 then 1 else 0)
    intro n
    by_cases hn : n = 0
    · simp [scaledBound,hn]
    rw [ite_eq_left hn,add_comm]
    simpa only [scaledBound,one_pow,one_mul] using scaled_area 1 n d hd
  have h := price.add G.direct (G.transfer U - G.direct)
  rw [add_sub_cancel] at h
  rw [wires,add_right_comm,Nat.cast_add]
  exact h.trans (add_le_add direct (G.scaled_residual U hd price))

end Scaled
end Net

end FourierEndpoint.WireNetwork
