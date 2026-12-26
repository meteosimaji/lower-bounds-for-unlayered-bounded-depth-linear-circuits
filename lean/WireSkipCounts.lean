import WireAmplify
import WireShort

/-! Count nonadjacent wires at their endpoints, even when the active
set of interior vertices shrinks. -/
namespace FourierEndpoint.WireNetwork
open Finset

variable {K I O V : Type*} {d : ℕ}

namespace Side

variable [CommRing K] [DecidableEq K] [Fintype I] (A : Side K I V)

/-- Nonadjacent predecessors, including source wires when the receiver
is above level one. -/
def skipDegree (U : Finset V) (v : V) : ℕ :=
  A.degree U v - A.adjacent.degree U v

theorem skipDegree_eq (U : Finset V) (v : V) :
    A.skipDegree U v =
      (if A.level v = 1 then 0 else nnz (A.external v)) +
      (U.filter fun u => A.edge v u ≠ 0 ∧ A.level u + 1 ≠ A.level v).card := by
  have hext : nnz (A.external v) = nnz (A.adjacent.external v) +
      (if A.level v = 1 then 0 else nnz (A.external v)) := by
    by_cases h : A.level v = 1 <;> simp [adjacent,h,nnz,nz]
  have hint : (A.parents U v).card = (A.adjacent.parents U v).card +
      (U.filter fun u => A.edge v u ≠ 0 ∧ A.level u + 1 ≠ A.level v).card := by
    simp only [parents,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : A.level u + 1 = A.level v <;>
      by_cases e : A.edge v u = 0 <;> simp [adjacent,h,e]
  unfold skipDegree degree
  omega

theorem skipDegree_add_adjacent (U : Finset V) (v : V) :
    A.skipDegree U v + A.adjacent.degree U v = A.degree U v :=
  Nat.sub_add_cancel (A.degree_adjacent U v)

theorem skipDegree_mono {U W : Finset V} (sub : W ⊆ U) (v : V) :
    A.skipDegree W v ≤ A.skipDegree U v := by
  rw [skipDegree_eq,skipDegree_eq]
  exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _

end Side

namespace Net
variable [CommRing K] [DecidableEq K] [Fintype I] [Fintype O]
    (G : Net K I O V d)

def skipInside (U : Finset V) : ℕ := G.inside U - G.adjacent.inside U

theorem inside_adjacent_le (U : Finset V) :
    G.adjacent.inside U ≤ G.inside U := by
  unfold inside
  rw [G.backward_adjacent]
  apply sum_le_sum
  intro v _
  apply Nat.add_le_add (G.forward.degree_adjacent U v)
  apply card_le_card
  intro o ho
  rw [mem_nz] at ho ⊢
  by_contra he
  simp [Side.adjacent,he] at ho

theorem skipInside_add_adjacent (U : Finset V) :
    G.skipInside U + G.adjacent.inside U = G.inside U :=
  Nat.sub_add_cancel (G.inside_adjacent_le U)

theorem adjacent_wires_eq (U : Finset V) :
    G.adjacent.wires U = G.adjacent.inside U := by
  simp [wires,bypass,adjacent,nnz,nz]

theorem wires_split_skip (U : Finset V) :
    G.wires U = G.bypass + G.skipInside U + G.adjacent.wires U := by
  rw [G.adjacent_wires_eq]
  have h := G.skipInside_add_adjacent U
  unfold wires
  omega

variable [DecidableEq V]

theorem inside_erase_degrees {U : Finset V} {p : V} (hp : p ∈ U) :
    G.inside U = G.forward.degree U p + G.backward.degree U p +
      G.inside (U.erase p) := by
  have h := G.inside_erase hp
  unfold peak other at h
  omega

theorem skipInside_erase {U : Finset V} {p : V} (hp : p ∈ U) :
    G.skipInside U = G.forward.skipDegree U p + G.backward.skipDegree U p +
      G.skipInside (U.erase p) := by
  have h := G.inside_erase_degrees hp
  have ha := G.adjacent.inside_erase_degrees hp
  rw [G.backward_adjacent] at ha
  change G.adjacent.inside U = G.forward.adjacent.degree U p +
    G.backward.adjacent.degree U p + G.adjacent.inside (U.erase p) at ha
  have hf := G.forward.skipDegree_add_adjacent U p
  have hb := G.backward.skipDegree_add_adjacent U p
  have hs := G.skipInside_add_adjacent U
  have ht := G.skipInside_add_adjacent (U.erase p)
  omega

end Net
end FourierEndpoint.WireNetwork
