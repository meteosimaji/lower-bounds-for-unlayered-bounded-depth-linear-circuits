import WireSupport

namespace FourierEndpoint.WireNetwork

open Finset

variable {K L I O V : Type} [Field K] [Field L] {d : ℕ}

namespace Net

variable (G : Net K I O V d) (f : K →+* L)

def mapField : Net L I O V d where
  depth := G.depth
  forward := {
    level := G.forward.level
    pos := G.forward.pos
    external := G.forward.external.map f
    edge := G.forward.edge.map f
    earlier := by
      intro v u h
      exact G.forward.earlier v u (by simpa using h)
  }
  below := G.below
  sink := G.sink.map f
  direct := G.direct.map f

theorem mapField_signal (U : Finset V) :
    (G.mapField f).forward.signal U = fun v i => f (G.forward.signal U v i) := by
  symm
  apply Side.signal_unique
  intro v i
  rw [G.forward.signal_eq]
  simp only [mapField, Matrix.map_apply, map_add, map_sum, map_mul]

theorem mapField_transfer (U : Finset V) :
    (G.mapField f).transfer U = (G.transfer U).map f := by
  ext o i
  rw [transfer, Matrix.of_apply, Matrix.map_apply, transfer, Matrix.of_apply, G.mapField_signal]
  simp only [mapField, Matrix.map_apply, map_add, map_sum, map_mul]

variable [DecidableEq K] [DecidableEq L] [Fintype I] [Fintype O]

theorem mapField_wires (U : Finset V) :
    (G.mapField f).wires U = G.wires U := by
  simp only [wires, bypass, inside, Side.degree, Side.parents, nnz, nz, card_filter]
  simp [mapField,backward]
  refine sum_congr rfl fun v _ => congrArg₂ Nat.add rfl ?_
  refine sum_congr rfl fun i _ => ?_
  by_cases h : G.sink i v = 0 <;> simp [h]

end Net

theorem nnz_mapField [DecidableEq K] [DecidableEq L] [Fintype I] (f : K →+* L)
    (x : I → K) : nnz (fun i => f (x i)) = nnz x := by
  simp [nnz,nz]

end FourierEndpoint.WireNetwork
