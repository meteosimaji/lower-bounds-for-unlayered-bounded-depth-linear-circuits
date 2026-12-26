import WireThree
import WireRelayPrice

namespace FourierEndpoint.WireNetwork.Net

open Finset

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq I] [DecidableEq O]
  (C : Net K I O V d) (hd : 3 ≤ d)

theorem singleRelay_boundary : (C.singleRelay hd).BoundaryAdjacent :=
  ⟨C.singleRelay_source hd, C.singleRelay_sink hd, rfl⟩

variable [Fintype I] [Fintype O] [Fintype V]

omit [DecidableEq I] [DecidableEq O] in
theorem threeActive_univ : threeActive (I:=I) (O:=O) (univ : Finset V) = univ := by
  ext x
  rcases x with v|i|o <;> simp [threeActive]

theorem singleRelay_full_transfer : (C.singleRelay hd).transfer univ = C.transfer univ := by
  simpa only [threeActive_univ] using C.singleRelay_transfer hd univ

theorem singleRelay_full_wires [DecidableEq K] :
    (C.singleRelay hd).wires univ = C.wires univ + (Fintype.card I + Fintype.card O) := by
  simpa only [threeActive_univ,add_assoc] using C.singleRelay_wires hd univ

end FourierEndpoint.WireNetwork.Net
