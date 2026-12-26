import WireShort

/-! Transfer a layered bound to circuits with skips. The two prices, the
interpolation inequality and the layered estimate are explicit premises. -/
namespace FourierEndpoint.WireNetwork.Net

open Finset

variable {K I O V R : Type*} {d : ℕ} [CommRing K] [DecidableEq K]
  [Fintype I] [Fintype O] (G : Net K I O V d) (U : Finset V)

theorem adjacent_wires : G.adjacent.wires U ≤ G.inside U := by
  have trivial : G.adjacent.bypass = 0 := by
    simp [bypass,adjacent,nnz,nz]
  rw [wires,trivial,zero_add]
  apply sum_le_sum
  intro v _
  apply Nat.add_le_add (G.forward.degree_adjacent U v)
  rw [G.backward_adjacent]
  apply card_le_card
  intro o h
  rw [mem_nz] at h ⊢
  by_contra ne
  simp [Side.adjacent,ne] at h

variable [DecidableEq V] [Nontrivial K] [CommSemiring R] [PartialOrder R]
  [IsOrderedRing R] [CharZero R] {φ ψ : Matrix O I K → R}

/-- Pay twice the peak at every step. A direct wire is only paid once. -/
theorem short_price (hd : 2 ≤ d) (price : Priced ψ (rootBound (d-1))) :
    ψ (G.transfer U - G.adjacent.transfer U) ≤ ((G.bypass + 2*G.inside U : ℕ) : R) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨p,hp,high⟩ := exists_max_image U (G.peak U) h
      obtain ⟨back,front⟩ := G.short_areas hp high
      have tail := ih _ (erase_ssubset hp)
      rw [G.short_erase hp]
      refine (price.add _ _).trans ((add_le_add ((price.add _ _).trans
        (add_le_add (price.outer _ _ _ back) (price.outer _ _ _ front))) tail).trans ?_)
      rw [← Nat.cast_add,← Nat.cast_add,G.inside_erase hp]
      exact Nat.cast_le.mpr (by omega)
    have dr : ψ G.direct ≤ (G.bypass : R) :=
      price.at_rows G.direct id (fun _ => Nat.le_pow (by omega : 0 < d-1))
    rw [not_nonempty_iff_eq_empty.mp h,G.transfer_empty,G.adjacent.transfer_empty]
    change ψ (G.direct - 0) ≤ _
    simpa [inside] using dr

/-- At the price for depth d, the short paths contribute an error whose
d-th power involves their rank and a budget for depth d-1. -/
theorem short_interpolate (hd : 2 ≤ d) (price : Priced ψ (rootBound (d-1)))
    (nonnegative : ∀ M, 0 ≤ ψ M)
    (interpolate : ∀ M, φ M ^ d ≤ (M.rank : R) * ψ M ^ (d-1)) :
    let B := G.transfer U - G.adjacent.transfer U
    φ B ^ d ≤ (B.rank : R) * ((G.bypass + 2*G.inside U : ℕ) : R) ^ (d-1) := by
  intro B
  exact (interpolate B).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nonnegative B) (G.short_price U hd price) _) (Nat.cast_nonneg _))

/-- The coefficient of the leading term is d. The premise on adjacent
wires only concerns the matrix of the full-length paths. -/
theorem transfer_layered (hd : 2 ≤ d)
    (front : Priced φ (rootBound d)) (price : Priced ψ (rootBound (d-1)))
    (pos : ∀ M, 0 ≤ φ M) (nonnegative : ∀ M, 0 ≤ ψ M)
    (interpolate : ∀ M, φ M ^ d ≤ (M.rank : R) * ψ M ^ (d-1))
    (layered : (d : R) * φ (G.adjacent.transfer U) ≤ (G.adjacent.wires U : R)) :
    ∃ e : R, 0 ≤ e ∧ e^d ≤ (Fintype.card O : R) * (2 * (G.wires U : R))^(d-1) ∧
      (d : R) * φ (G.transfer U) ≤ (G.wires U : R) + (d : R) * e := by
  let A := G.adjacent.transfer U
  let B := G.transfer U - A
  refine ⟨φ B,pos _,?_,?_⟩
  · refine (G.short_interpolate U hd price nonnegative interpolate).trans ?_
    have le : ((G.bypass + 2*G.inside U : ℕ) : R) ≤ 2 * (G.wires U : R) := by
      rw [← Nat.cast_two (R := R),← Nat.cast_mul]
      exact Nat.cast_le.mpr (by unfold wires; omega)
    exact mul_le_mul (Nat.cast_le.mpr B.rank_le_card_height)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) le _) (pow_nonneg (Nat.cast_nonneg _) _)
      (Nat.cast_nonneg _)
  have h : φ (G.transfer U) ≤ φ A + φ B := by
    have := front.add A B
    simpa only [B, add_sub_cancel] using this
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans ?_
  rw [mul_add]
  exact add_le_add_left (layered.trans
    (Nat.cast_le.mpr ((G.adjacent_wires U).trans (Nat.le_add_left _ _)))) _

end FourierEndpoint.WireNetwork.Net
