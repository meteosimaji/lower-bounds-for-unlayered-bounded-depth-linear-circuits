import WireDirectTrim

open Finset

namespace FourierEndpoint.WireNetwork

open Marked

variable {I O K V J : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    [Fintype V] [Fintype J]

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem Net.two_transfer (C : Net K I O V 2) :
    C.transfer univ = C.direct + C.sink * C.forward.external := by
  have hl (v : V) : C.forward.level v = 1 := by
    have hi := C.forward.pos v
    have hu := C.below v
    omega
  have hn (v w : V) : C.forward.edge v w = 0 := by
    by_contra h
    have hx := C.forward.earlier _ _ h
    rw [hl,hl] at hx
    omega
  have hs (v : V) (i : I) : C.forward.signal univ v i = C.forward.external v i := by
    rw [Side.signal_eq]
    simp [hn]
  ext o i
  simp [Net.transfer,Matrix.mul_apply,hs]

theorem Net.two_cost (C : Net K I O V 2) :
    entries C.direct + entries C.sink + entries C.forward.external ≤ C.wires univ := by
  rw [← entries_transpose C.sink, add_assoc, Net.wires]
  refine Nat.add_le_add_left ?_ _
  rw [entries, entries, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [Side.degree]
  change nnz (C.sink.transpose v) + nnz (C.forward.external v) ≤
    _ + nnz (C.sink.transpose v)
  omega

theorem Unleveled.two_factors (C : Unleveled K I O V) (hd : C.DepthAtMost 2)
    {M : Matrix O I K} (hm : C.Computes M) :
    ∃ (J' : Type) (_ : Fintype J') (D : Matrix O I K) (Q : Matrix O J' K)
        (A : Matrix J' I K),
      D + Q*A = M ∧
      entries D + entries Q + entries A ≤ C.wires := by
  classical
  let B := C.normalize hd
  exact ⟨_,inferInstance,B.direct,B.sink,B.forward.external,
    B.two_transfer.symm.trans (C.normalize_transfer hd hm), B.two_cost.trans (C.normalize_wires hd)⟩

omit [Fintype V] in
theorem reindex_entries {Y : Type} [Fintype Y] (Q : Matrix O J K) (p : Y ≃ O) :
    entries (Q.submatrix p id) = entries Q :=
  Equiv.sum_comp p (fun o => nnz (Q o))

end FourierEndpoint.WireNetwork
