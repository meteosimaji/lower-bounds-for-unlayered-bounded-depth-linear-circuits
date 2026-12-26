import WireAmplify

/-! Restrict the vertex type to the finite active set. This allows
finite-type layerification results to be used for an arbitrary vertex type. -/
namespace FourierEndpoint.WireNetwork
open Finset
namespace Net

variable {K I O V : Type*} {d : ℕ} [CommRing K] (G : Net K I O V d)

def restrictActive (U : Finset V) : Net K I O ↥U d where
  depth := G.depth
  forward := {
    level v := G.forward.level v.val
    pos v := G.forward.pos v.val
    external v i := G.forward.external v.val i
    edge v u := G.forward.edge v.val u.val
    earlier v u h := G.forward.earlier v.val u.val h
  }
  below v := G.below v.val
  sink o v := G.sink o v.val
  direct := G.direct

theorem restrictActive_signal (U : Finset V) :
    (G.restrictActive U).forward.signal univ =
      fun v i => G.forward.signal U v.val i := by
  symm
  apply (G.restrictActive U).forward.signal_unique
  intro v i
  rw [G.forward.signal_eq]
  change G.forward.external v.val i + _ = G.forward.external v.val i + _
  congr 1
  rw [Finset.univ_eq_attach]
  exact (Finset.sum_attach U (fun u => G.forward.edge v.val u * G.forward.signal U u i)).symm

theorem restrictActive_transfer (U : Finset V) :
    (G.restrictActive U).transfer univ = G.transfer U := by
  ext o i
  simp only [transfer, Matrix.of_apply, restrictActive_signal]
  change G.direct o i + _ = G.direct o i + _
  congr 1
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach U (fun v => G.sink o v * G.forward.signal U v i)

variable [DecidableEq K] [Fintype I] [Fintype O]

omit [Fintype O] in
theorem restrictActive_degree (U : Finset V) (v : ↥U) :
    (G.restrictActive U).forward.degree univ v = G.forward.degree U v.val := by
  unfold Side.degree Side.parents
  change nnz (G.forward.external v.val) + #((univ : Finset ↥U).filter fun u => G.forward.edge v.val u.val ≠ 0) =
    nnz (G.forward.external v.val) + #(U.filter fun u => G.forward.edge v.val u ≠ 0)
  congr 1
  simp only [card_filter]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach U (fun u => if G.forward.edge v.val u ≠ 0 then 1 else 0)

theorem restrictActive_wires (U : Finset V) :
    (G.restrictActive U).wires univ = G.wires U := by
  unfold wires inside
  simp_rw [G.restrictActive_degree U]
  change G.bypass + (∑ v : ↥U, (G.forward.degree U v.val + nnz (G.backward.external v.val))) =
    G.bypass + ∑ v ∈ U, (G.forward.degree U v + nnz (G.backward.external v))
  congr 1
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach U (fun v => G.forward.degree U v + nnz (G.backward.external v))

end Net
end FourierEndpoint.WireNetwork

#print axioms FourierEndpoint.WireNetwork.Net.restrictActive_transfer
#print axioms FourierEndpoint.WireNetwork.Net.restrictActive_wires
