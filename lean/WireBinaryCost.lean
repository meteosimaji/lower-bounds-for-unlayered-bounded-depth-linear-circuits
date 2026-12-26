import WireBinaryProgram

open Finset OAI.LinearAlgebra.FiniteFourier

namespace FourierEndpoint.WireNetwork

variable {I O V K : Type} {d : ℕ} [Field K] [DecidableEq K]
    [Fintype I] [Fintype V] [Fintype O]

namespace Net

variable (C : Net K I O V d)

def activeOutputs : ℕ :=
  (univ.filter fun o => 0 < nnz (C.direct o) + nnz (C.sink o)).card

def freeExcess : ℕ :=
  ∑ w, if nnz (C.allGates.signal univ w) ≤ 1 then C.allGates.excess w else 0

theorem binary_credit :
    complexity (C.transfer univ) + C.activeOutputs + C.activeCount + C.freeExcess ≤
      C.wires univ := by
  have h := C.allGates.binary_rows (C.transfer univ)
    (fun o => ⟨.inl o,by rw [C.allGates_signal]; rfl⟩)
  have hsum : (∑ w, C.allGates.binaryLoad w) + C.freeExcess = ∑ w, C.allGates.excess w := by
    rw [freeExcess,← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    unfold Side.binaryLoad
    split <;> omega
  have he : (univ.filter fun w => 0 < C.allGates.degree univ w).card =
      C.activeOutputs + C.activeCount := by
    simp only [activeOutputs,activeCount,card_filter,Fintype.sum_sum_type,
      C.degree_output,C.degree_inside]
  rw [← C.degree_sum,C.allGates.degree_count,he]
  omega

theorem binary_cost (hn : ∀ o, 0 < nnz (C.transfer univ o)) :
    complexity (C.transfer univ) + Fintype.card O + C.activeCount ≤ C.wires univ := by
  have pos (o : O) : 0 < nnz (C.direct o) + nnz (C.sink o) := by
    rw [← C.degree_output]
    apply C.allGates.signal_pos
    rw [C.allGates_signal]
    exact hn o
  have he : C.activeOutputs = Fintype.card O := by simp [activeOutputs,pos]
  have h := C.binary_credit
  omega

end Net

namespace Unleveled

variable (G : Unleveled K I O V)

noncomputable def fullLevels (hd : G.DepthAtMost d) : Net K I O V (d+2) where
  depth := by omega
  forward := {
    level v := G.height d v + 1
    pos _ := by omega
    external := G.external
    edge := G.edge
    earlier _ _ h := Nat.succ_lt_succ (G.height_step hd h)
  }
  below v := Nat.succ_lt_succ (Nat.lt_succ_of_le (hd.inner v _ (G.walk_height d v)))
  sink := G.sink
  direct := G.direct

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem fullLevels_transfer (hd : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M) :
    (G.fullLevels hd).transfer univ = M := by
  obtain ⟨f,hf,ho⟩ := hm
  have he : f = (G.fullLevels hd).forward.signal univ :=
    (G.fullLevels hd).forward.signal_unique _ _ hf
  ext o i
  rw [Net.transfer,Matrix.of_apply,← he]
  exact (ho o i).symm

def activeCount : ℕ :=
  (univ.filter fun v => 0 < nnz (G.external v) + nnz (G.edge v)).card

def activeOutputs : ℕ :=
  (univ.filter fun o => 0 < nnz (G.direct o) + nnz (G.sink o)).card

theorem fullLevels_wires (hd : G.DepthAtMost d) : (G.fullLevels hd).wires univ = G.wires :=
  rfl

omit [Fintype O] in
theorem fullLevels_count (hd : G.DepthAtMost d) : (G.fullLevels hd).activeCount = G.activeCount :=
  rfl

theorem binary_credit (hd : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M) :
    complexity M + G.activeOutputs + G.activeCount + (G.fullLevels hd).freeExcess ≤ G.wires := by
  rw [← G.fullLevels_transfer hd hm]
  exact (G.fullLevels hd).binary_credit

theorem binary_cost (hd : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M)
    (hn : ∀ o, 0 < nnz (M o)) :
    complexity M + Fintype.card O + G.activeCount ≤ G.wires := by
  rw [← G.fullLevels_transfer hd hm] at hn ⊢
  exact (G.fullLevels hd).binary_cost hn

end Unleveled

end FourierEndpoint.WireNetwork
