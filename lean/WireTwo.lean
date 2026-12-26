import WireAmplify

/-! Depth two with direct wires. Every path through an interior vertex has length
two, so the short-path matrix is exactly the matrix `Z` of direct wires. Bounding
its price by support and rank instead of by `nnz Z` gives the additive error `N`. -/
namespace FourierEndpoint.WireNetwork.Net

open Finset

universe u v w

variable {K R : Type*} [CommRing K] [DecidableEq K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {I : Type u} {O : Type v} {V : Type w} [Fintype I] [Fintype O] [DecidableEq V]

omit [DecidableEq K] [Fintype I] [Fintype O] in
/-- At depth two the transfer is the full-length part plus the direct wires. -/
theorem short_two (G : Net K I O V 2) (U : Finset V) :
    G.transfer U - G.adjacent.transfer U = G.direct := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨p, hp⟩ := h
      rw [G.short_erase hp, ih _ (erase_ssubset hp)]
      have l1 : G.forward.level p = 1 := by
        have := G.forward.pos p
        have := G.below p
        omega
      have b1 : G.backward.level p = 1 := by
        change 2 - G.forward.level p = 1
        omega
      rw [G.backward.loss_one U b1, G.forward.loss_one (U.erase p) l1]
      ext o i
      simp [Matrix.vecMulVec_apply]
    · rw [not_nonempty_iff_eq_empty.mp h, G.transfer_empty, G.adjacent.transfer_empty]
      simp [adjacent]

theorem price_two_min [Nontrivial K] [Archimedean R] (p : TensorPrice K R 2)
    (G : Net K I O V 2) (U : Finset V) {ψ : Matrix O I K → R} (q : UnitPrice ψ 1)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ 2 ≤ (M.rank : R) * ψ M) :
    2 * p.value (G.transfer U) ≤ (G.wires U : R) + (min (Fintype.card I) (Fintype.card O) : ℕ) := by
  set A := G.adjacent.transfer U
  set Z := G.direct
  have split : G.transfer U = A + Z := by
    have h2 := G.short_two U
    rw [sub_eq_iff_eq_add] at h2
    rw [h2, add_comm]
  have layered : (2 : R) * p.value A ≤ (G.inside U : R) := by
    have h := G.adjacent.price_layered p G.isLayered_adjacent U
    exact_mod_cast h.trans (Nat.cast_le.mpr (G.adjacent_wires U))
  have direct : ψ Z ≤ (G.bypass : R) :=
    (q.priced (by norm_num)).at_rows Z id (fun n ↦ by simp [rootBound])
  have rank : (Z.rank : R) ≤ (min (Fintype.card I) (Fintype.card O) : ℕ) := by exact_mod_cast le_min Z.rank_le_card_width Z.rank_le_card_height
  have hz : 0 ≤ p.value Z := p.unit.pos Z
  have hψ : 0 ≤ ψ Z := q.pos Z
  have square : p.value Z ^ 2 ≤ ((min (Fintype.card I) (Fintype.card O) : ℕ) : R) * G.bypass :=
    (interpolate Z).trans (mul_le_mul rank direct hψ (Nat.cast_nonneg _))
  have amgm : 2 * p.value Z ≤ ((min (Fintype.card I) (Fintype.card O) : ℕ) : R) + G.bypass := by
    have hN : (0 : R) ≤ (min (Fintype.card I) (Fintype.card O) : ℕ) := Nat.cast_nonneg _
    have hb : (0 : R) ≤ G.bypass := Nat.cast_nonneg _
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    nlinarith [sq_nonneg (((min (Fintype.card I) (Fintype.card O) : ℕ) : R) - G.bypass)]
  have total := p.unit.add A Z
  rw [split]
  have hw : (G.wires U : R) = G.bypass + G.inside U := by
    rw [wires, Nat.cast_add]
  rw [hw]
  linarith

/-- **Depth two.** A depth-two circuit with `S` wires, possibly including direct wires
from inputs to outputs, satisfies `2 φ(M) ≤ S + N`, where `N` is the number of
outputs. Here `ψ` is the support price at depth one. -/
theorem price_two [Nontrivial K] [Archimedean R] (p : TensorPrice K R 2)
    (G : Net K I O V 2) (U : Finset V) {ψ : Matrix O I K → R} (q : UnitPrice ψ 1)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ 2 ≤ (M.rank : R) * ψ M) :
    2 * p.value (G.transfer U) ≤ (G.wires U : R) + Fintype.card O := by
  exact (G.price_two_min p U q interpolate).trans
    (add_le_add le_rfl (Nat.cast_le.mpr (min_le_right _ _)))

end FourierEndpoint.WireNetwork.Net
