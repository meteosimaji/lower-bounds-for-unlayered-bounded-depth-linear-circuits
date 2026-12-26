import WireFormalPrice
import WireFormalExpansion
import WireSharp

open Finset

namespace FourierEndpoint.WireNetwork

open Marked

namespace Net

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] (C : Net K I O V d)

noncomputable def effectiveMass (U : Finset V) : ℝ :=
  mass (fun t : ↥(tags ((C.withTags U).transfer U)) => t.val)
    (fun t => coeff ((C.withTags U).transfer U) t.val)

noncomputable def effectiveRank (U : Finset V) (h : Fin (d-1)) : ℕ :=
  formalCost (fun t : ↥(tags ((C.withTags U).transfer U)) => t.val)
    (fun t => coeff ((C.withTags U).transfer U) t.val) h

theorem effectiveMass_le (U : Finset V) : C.effectiveMass U ≤ C.sourceWires U :=
  C.transfer_mass U

theorem effectiveRank_le [DecidableEq V] (U : Finset V) (h : Fin (d-1)) :
    C.effectiveRank U h ≤ C.outWires U h + C.skipCost U h :=
  (C.level_resolution U h).formal_bound (C.transfer_tag_pos U)

theorem price_effective (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d)
    (cap : Cap p) (U : Finset V) :
    p.value (C.transfer U)^d ≤ C.effectiveMass U * ∏ h, (C.effectiveRank U h : ℝ) := by
  have main := formal_price hd p cap
    (fun t : ↥(tags ((C.withTags U).transfer U)) => t.val)
    (fun t => coeff ((C.withTags U).transfer U) t.val) (C.transfer_tag_pos U)
  rw [coeff_sum,C.withTags_transfer] at main
  exact main

theorem effective_sum (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d)
    (cap : Cap p) (U : Finset V) :
    (d:ℝ) * p.value (C.transfer U) ≤ C.effectiveMass U + ∑ h, (C.effectiveRank U h : ℝ) := by
  have card : Fintype.card (Option (Fin (d-1))) = d := by
    rw [Fintype.card_option,Fintype.card_fin]; omega
  let cost : Option (Fin (d-1)) → ℝ := fun j =>
    Option.elim j (C.effectiveMass U) fun h => (C.effectiveRank U h : ℝ)
  have bound : p.value (C.transfer U)^d ≤ ∏ j, cost j := by
    rw [Fintype.prod_option]
    exact C.price_effective hd p cap U
  have nonneg : ∀ j, 0 ≤ cost j
    | none => mass_nonneg _ _
    | some _ => Nat.cast_nonneg _
  have h := price_of_volume C.depth card (p.unit.pos _) cost nonneg bound
  rw [Fintype.sum_option] at h
  exact h

end Net

end FourierEndpoint.WireNetwork
