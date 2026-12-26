import WireLayered

/-! Wire totals for individual layers. Layer i joins height i to i+1.
An input has height zero. -/
namespace FourierEndpoint.WireNetwork

open Finset

variable {K I O V : Type*} {d : ℕ}

structure Side.Steps [Zero K] (A : Side K I V) : Prop where
  source : ∀ v i, A.external v i ≠ 0 → A.level v = 1
  step : ∀ v u, A.edge v u ≠ 0 → A.level u + 1 = A.level v

theorem Side.adjacent_steps [CommRing K] (A : Side K I V) : A.adjacent.Steps where
  source v i ne := by
    simp [adjacent] at ne
    exact ne.1
  step v u ne := by
    simp [adjacent] at ne
    exact ne.1

namespace Net

variable [CommRing K] (G : Net K I O V d)

/-- Internal and external edges in both orientations have length one.
The depth-one case is kept separate. -/
structure Layered : Prop where
  first : G.forward.Steps
  last : G.backward.Steps
  nodirect : G.direct = 0

theorem isLayered_adjacent : G.adjacent.Layered where
  first := G.forward.adjacent_steps
  last := by rw [G.backward_adjacent]; exact G.backward.adjacent_steps
  nodirect := rfl

variable [DecidableEq K] [Fintype I] [Fintype O]

/-- Incoming edges are counted at their target. Only edges to the output
are counted at their source. -/
def port (U : Finset V) (k : ℕ) (v : V) : ℕ :=
  (if G.forward.level v - 1 = k then G.forward.degree U v else 0) +
  (if G.forward.level v = k then nnz (G.backward.external v) else 0)

def layer (U : Finset V) (k : ℕ) : ℕ := ∑ v ∈ U, G.port U k v

theorem layers_sum (U : Finset V) : ∑ k ∈ range d, G.layer U k = G.inside U := by
  unfold layer port inside
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have mem : G.forward.level v ∈ range d := mem_range.mpr (G.below v)
  have mem' : G.forward.level v - 1 ∈ range d :=
    mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (G.below v))
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left mem',ite_eq_left mem]

theorem layer_mono {U W : Finset V} (sub : W ⊆ U) (k : ℕ) :
    G.layer W k ≤ G.layer U k := by
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro v _
  unfold port
  apply Nat.add_le_add_right
  split
  · exact G.forward.degree_mono sub v
  exact le_rfl

omit [Fintype I] in
theorem tail_height (H : G.Layered) {v : V} (pos : nnz (G.backward.external v) ≠ 0) :
    G.forward.level v + 1 = d := by
  obtain ⟨o,mem⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  have : d - G.forward.level v = 1 := H.last.source v o ((mem_nz ..).mp mem)
  omega

variable [DecidableEq V]

/-- Each incident edge of a deleted vertex disappears in the layer
determined by the corresponding side of the vertex. -/
theorem layer_erase (H : G.Layered) {U : Finset V} {p : V}
    (hp : p ∈ U) (k : ℕ) :
    G.layer U k =
      (if G.forward.level p - 1 = k then G.forward.degree U p else 0) +
      (if G.forward.level p = k then G.backward.degree U p else 0) +
      G.layer (U.erase p) k := by
  have one (v : V) : G.port U k v = G.port (U.erase p) k v +
      (if G.forward.level p = k then if G.forward.edge v p ≠ 0 then 1 else 0 else 0) := by
    have deg : G.forward.degree U v = G.forward.degree (U.erase p) v +
        if G.forward.edge v p ≠ 0 then 1 else 0 := by
      simp only [Side.degree,Side.parents,card_filter]
      rw [← sum_erase_add U (fun u => if G.forward.edge v u ≠ 0 then 1 else 0) hp,add_assoc]
    rw [port,port,deg]
    by_cases edge : G.forward.edge v p = 0
    · simp [edge]
    have ht := H.first.step v p edge
    rw [← ht,Nat.add_sub_cancel]
    split <;> omega
  have out : (∑ v ∈ U.erase p, if G.forward.edge v p ≠ 0 then 1 else 0) =
      (G.backward.parents U p).card := by
    have diag : G.forward.edge p p = 0 := by
      by_contra ne
      exact (lt_irrefl _) (G.forward.earlier _ _ ne)
    change _ = (U.filter fun v => G.forward.edge v p ≠ 0).card
    rw [card_filter,← sum_erase_add _ _ hp,diag]
    simp
  have remaining : ∑ v ∈ U.erase p, G.port U k v = G.layer (U.erase p) k +
      (if G.forward.level p = k then (G.backward.parents U p).card else 0) := by
    simp_rw [one]
    rw [sum_add_distrib,sum_ite_irrel,out,sum_const_zero]
    rfl
  rw [layer,← add_sum_erase _ _ hp,remaining,port]
  have deg : G.backward.degree U p = nnz (G.backward.external p) +
      (G.backward.parents U p).card := rfl
  rw [deg]
  split_ifs <;> omega

theorem degree_le_layer (H : G.Layered) {U : Finset V} {p : V} (hp : p ∈ U) :
    G.forward.degree U p ≤ G.layer U (G.forward.level p - 1) ∧
      G.backward.degree U p ≤ G.layer U (G.forward.level p) := by
  rw [G.layer_erase H hp,G.layer_erase H hp (G.forward.level p)]
  simp only [ite_true]
  omega

end Net
end FourierEndpoint.WireNetwork
