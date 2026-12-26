import WireJointBound
import WireJointFour

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [DecidableEq V] (G : Net K I O V d)

theorem price_joint (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interp : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (d:ℝ)*z*p.value (G.transfer U) ≤
      (G.wires U:ℝ) + rankCharge d (d-1) z*↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  have h := (G.restrictActive U).price_joint_on hd p q interp (range (d-1)) Subset.rfl
    (by rw [card_range]; omega) (fun _ h h' => (h' h).elim) hz hl
  simpa only [card_range,restrictActive_transfer,restrictActive_wires] using h

theorem price_joint_relay [DecidableEq I] [DecidableEq O] (hd : 4 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interp : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (d:ℝ)*z*p.value (G.transfer U) ≤
      (G.wires U:ℝ) + ((Fintype.card I:ℝ)+Fintype.card O) +
      rankCharge d (d-3) z*↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  let C := G.restrictActive U
  have hb := C.singleRelay_boundary (by omega)
  have hc : (Ico 1 (d-2)).card = d-3 := by rw [Nat.card_Ico]; omega
  have h := (C.singleRelay (by omega)).price_joint_on (by omega) p q interp (Ico 1 (d-2))
    (by intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega)
    (by rw [hc]; omega)
    (by
      intro j hj he
      rw [mem_Ico] at he
      rw [mem_range] at hj
      rcases (show j = 0 ∨ j = d-2 by omega) with rfl|rfl
      · exact hb.trim_one
      · exact hb.trim_last (by omega))
    hz hl
  rw [C.singleRelay_full_transfer (by omega),C.singleRelay_full_wires (by omega),hc] at h
  simpa only [C,restrictActive_transfer,restrictActive_wires,Nat.cast_add] using h

end FourierEndpoint.WireNetwork.Net
