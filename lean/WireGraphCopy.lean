import WireGraphStars

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

variable {K X Z : Type} [Field K] (M : Matrix X Z K)

theorem edge_eq (e f : Edge M) :
    e = f ↔ e.1 = f.1 ∧ e.2.val = f.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  obtain ⟨z, x⟩ := e
  obtain ⟨w, y⟩ := f
  change z = w ∧ x.val = y.val → _
  rintro ⟨rfl, h⟩
  exact congrArg (Sigma.mk z) (Subtype.ext h)

theorem copy_test [Fintype Z] (e f u : Edge M) (z : Z) :
    (if u = e ∧ z = e.1 ∧ f = e then (1 : K) else 0) =
    if Fintype.equivFin Z u.1 = Fintype.equivFin Z e.1 then
      if u.2.val = e.2.val ∧ z = e.1 ∧ e = f then (1 : K) else 0
    else 0 := by
  simp only [edge_eq M u e, Equiv.apply_eq_iff_eq, eq_comm (a := f) (b := e)]
  by_cases hz : u.1 = e.1 <;> simp [hz]

variable [Fintype X] [Fintype Z]

def copied : Raw (Fin 4) K :=
  (colored M).appendLabel 0 (Fin (Fintype.card Z))
    (fun v => Fintype.equivFin Z (show Edge M from v 2).1)

theorem stars_restrict : (stars M).Restricts (copied M) := by
  let read : ∀ i, starLeg M i → (copied M).Leg i :=
    four (F := fun i => starLeg M i → (copied M).Leg i)
      (fun u => ((pick M (i := 0) (by decide) u).2.val, fun _ => Fintype.equivFin Z u.1))
      (fun v => (v.1, fun _ => Fintype.equivFin Z v.1))
      (fun e => (pick M (i := 2) (by decide) e, fun _ => Fintype.equivFin Z e.1))
      (fun f => (pick M (i := 3) (by decide) f, fun _ => Fintype.equivFin Z f.1))
  apply sample (copied M) _ read (fun _ _ => 1)
  intro v
  rw [prod_const_one, mul_one]
  erw [stars_value M v]
  erw [copy_test M (pick M (i := 2) (by decide) (v 2)) (pick M (i := 3) (by decide) (v 3))
    (pick M (i := 0) (by decide) (v 0)) (v 1).1]
  unfold copied
  simp only [Raw.appendLabel]
  congr 1

theorem copy_cost [Nonempty Z] (P : SpectralPlacementPrices K Plane) (u : Fin 4 → Plane) :
    P.price (copied M) u ≤ P.price (colored M) u +
      ((dist (u 2) (u 0) + dist (u 1) (u 0) - dist (u 2) (u 1)) / 2) *
        Real.logb 2 (Fintype.card Z) := by
  apply planeCopying_of_spectralPrices P (colored M) u ![2, 1, 0] Fintype.card_pos
    (fun (e : Edge M) => Fintype.equivFin Z e.1) (Fintype.equivFin Z)
  intro q h
  let e : Edge M := q 2
  let f : Edge M := q 3
  let z : Z := q 1
  let x : X := q 0
  change (if x = e.2.val ∧ z = e.1 ∧ e = f then (1 : K) else 0) ≠ 0 at h
  split at h
  · rename_i he
    exact congrArg (Fintype.equivFin Z) he.2.1.symm
  exact (h rfl).elim

end

end FourierEndpoint.WireNetwork.WeightedGraph
