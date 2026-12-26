import WirePadTransferOrig

namespace FourierEndpoint.WireNetwork
open Finset
namespace Net

variable {K I O V : Type*} {d : ℕ} [CommRing K] [Nontrivial K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype V]
    [DecidableEq I] [DecidableEq O] [DecidableEq V]
    (G : Net K I O V d)

/-- Edge-labelled relays preserve the full weighted transfer, including
all cancellations and all direct source-to-output wires. -/
theorem pad_transfer (U : Finset V) (hd : 2 ≤ d) :
    (G.pad U).transfer univ = G.transfer U := by
  ext o i
  change 0 + (∑ v : PadVertex I O V d,
    (G.pad U).sink o v * (G.pad U).forward.signal univ v i) = G.transfer U o i
  rw [zero_add]
  simp_rw [G.padSignal_eq_of_original U (fun v i => G.padOriginal_recurrence U i v)]
  exact G.padOutput_expected U o i hd

end Net
end FourierEndpoint.WireNetwork
