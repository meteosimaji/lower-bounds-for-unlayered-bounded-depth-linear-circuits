import WireGraphColor
import OAI.LinearAlgebra.FiniteFourier.PlaneCopying

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

variable {K X Z : Type} [Field K] (M : Matrix X Z K)

def triangle : Finset (Fin 4) := {0, 2, 3}

abbrev branch (z : Z) (i : Fin 4) := MaskLeg triangle (Neighbors M z) i

abbrev starLeg (i : Fin 4) := Σ z, branch M z i

def pick {i : Fin 4} (hi : i ∈ triangle) (v : starLeg M i) : Edge M :=
  ⟨v.1, v.2 hi⟩

def beam (z : Z) (x : Neighbors M z) (i : Fin 4) : branch M z i :=
  fun _ => x

def spoke (e : Edge M) := Crossing.sumBasis (beam M) e

theorem pick_spoke {i : Fin 4} (hi : i ∈ triangle) (e : Edge M) :
    pick M hi (spoke M e i) = e := rfl

theorem spoke_pick {i : Fin 4} (hi : i ∈ triangle) (v : starLeg M i) :
    spoke M (pick M hi v) i = v := by
  obtain ⟨z, x⟩ := v
  refine congrArg (Sigma.mk z) ?_
  funext _
  rfl

theorem other_spoke (v : starLeg M 1) (e : Edge M) :
    v = spoke M e 1 ↔ v.1 = e.1 := by
  constructor
  · rintro rfl
    rfl
  obtain ⟨z, x⟩ := v
  obtain ⟨w, y⟩ := e
  change z = w → _
  rintro rfl
  refine congrArg (Sigma.mk z) ?_
  funext h
  exact ((by decide : (1 : Fin 4) ∉ triangle) h).elim

theorem star_eq (v : ∀ i, starLeg M i) (e : Edge M) :
    v = spoke M e ↔ pick M (i := 0) (by decide) (v 0) = e ∧ (v 1).1 = e.1 ∧
      pick M (i := 2) (by decide) (v 2) = e ∧ pick M (i := 3) (by decide) (v 3) = e := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  rintro ⟨h₀, h₁, h₂, h₃⟩
  funext i
  fin_cases i
  · exact h₀ ▸ (spoke_pick M (i := 0) (by decide) (v 0)).symm
  · exact (other_spoke M (v 1) e).mpr h₁
  · exact h₂ ▸ (spoke_pick M (i := 2) (by decide) (v 2)).symm
  · exact h₃ ▸ (spoke_pick M (i := 3) (by decide) (v 3)).symm

variable [Fintype X] [Fintype Z]

instance beamFintype (z : Z) (i : Fin 4) : Fintype (branch M z i) :=
  Fintype.ofFinite _

def stars : Raw (Fin 4) K :=
  basisRaw (spoke M)

theorem stars_value (v : ∀ i, starLeg M i) :
    let e := pick M (i := 2) (by decide) (v 2)
    (stars M).coeff v = if pick M (i := 0) (by decide) (v 0) = e ∧ (v 1).1 = e.1 ∧
      pick M (i := 3) (by decide) (v 3) = e then 1 else 0 := by
  intro e
  simp only [stars, basisRaw, Crossing.basisTensor]
  rw [sum_eq_single_of_mem e (mem_univ _)]
  · simp only [star_eq, show pick M (i := 2) (by decide) (v 2) = e from rfl, true_and]
  intro f _ hf
  exact ite_eq_right fun h => hf ((star_eq M v f).mp h).2.2.1.symm

end

end FourierEndpoint.WireNetwork.WeightedGraph
