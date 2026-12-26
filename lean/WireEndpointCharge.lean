import WireChargeBound

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    [Fintype O] {d : ℕ} (C : Net K I O V d)

noncomputable def endpointCredit (o : O) : ℕ :=
  (C.nearSignals (C.forward.generators (Fintype.card I - 2)) 2 o).card +
    (C.nearSignals (C.forward.extra (Fintype.card I - 2)) 2 o).card

theorem total_credit (hs : RowDistance (C.transfer univ) 5) :
    ∑ o, C.endpointCredit o ≤ (C.forward.generators (Fintype.card I - 2)).card +
      (C.forward.extra (Fintype.card I - 2)).card := by
  unfold endpointCredit
  rw [sum_add_distrib]
  exact Nat.add_le_add (C.near_count _ _ (by decide : 2+2 < 5) hs)
    (C.near_count _ _ (by decide : 2+2 < 5) hs)

omit [Fintype O] in
theorem pair_credit (hn : 4 ≤ Fintype.card I) {o : O}
    (hf : Fintype.card I ≤ nnz (C.transfer univ o))
    (hb : nnz (C.sink o) = 1) (hd : nnz (C.direct o) = 2) :
    1 ≤ C.endpointCredit o := by
  obtain ⟨v,hv,he,h⟩ := C.single_signal hb
  obtain ⟨u,hu,c,hc⟩ := C.forward.is_multiple (Fintype.card I - 2)
    (by omega) v (by omega)
  have hne : c ≠ 0 := by
    intro hz
    rw [hc,hz,zero_smul] at h
    rw [show nnz (0 : I → K) = 0 by simp [nnz,nz]] at h
    omega
  apply Nat.le_add_right_of_le
  apply card_pos.mpr
  refine ⟨u,(C.mem_nearSignals ..).mpr ⟨hu,C.sink o v * c,mul_ne_zero hv hne,
    nz (C.direct o),hd.le,?_⟩⟩
  intro i hi
  have hd' : C.direct o i = 0 := not_not.mp (mt (mem_nz ..).mpr hi)
  rw [he,hd',zero_add,hc,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem direct_credit (hn : 5 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o)) :
    C.bypass + 2 * C.lightOutputs.card ≤
      C.directRows + 2 * (∑ o, C.charge o) + ∑ o, C.endpointCredit o := by
  rw [bypass,directRows,card_filter,lightOutputs,card_filter,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro o _
  have h0 : nnz (C.sink o) = 0 → Fintype.card I ≤ nnz (C.direct o) :=
    fun h => (hf o).trans (C.no_sink_row o h)
  have h1 : nnz (C.sink o) = 1 ∧ nnz (C.direct o) ≤ 1 → 2 ≤ C.endpointCredit o :=
    fun h => C.light_charge (by omega) hf (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h2 := C.pair_credit (by omega) (hf o)
  unfold charge incoming
  split_ifs <;> omega

theorem overhead_credit (hn : 4 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 5) (hw : C.wires univ < 5 * Fintype.card O) :
    Fintype.card I + (∑ o, C.endpointCredit o) ≤ (∑ v, C.forward.overhead v) + 5 := by
  have h := C.total_credit hs
  by_cases h0 : (C.forward.generators (Fintype.card I - 2)).Nonempty
  · have he := C.forward.double_charge h0
    omega
  have h0' := not_nonempty_iff_eq_empty.mp h0
  unfold Side.extra at h
  rw [h0',filter_empty,card_empty] at h
  rw [C.wires_overhead] at hw
  obtain ⟨o,ho⟩ : ∃ o, C.incoming o < 5 := by
    by_contra! he
    have ha := sum_le_sum (s:=univ) fun o _ => he o
    rw [sum_const,card_univ,smul_eq_mul,mul_comm] at ha
    omega
  have hb := (hf o).trans (C.row_expansion o)
  have he := sum_le_sum (s:=univ) fun v _ => C.forward.excess_le_overhead v
  omega

theorem bypass_bound (hn : 5 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 5)
    (hr : (C.transfer univ).rank = Fintype.card O)
    (hw : C.wires univ < 5 * Fintype.card O) :
    Fintype.card I + 3 * Fintype.card O + C.lightOutputs.card + C.bypass ≤
      C.wires univ + 5 + C.directRows + (∑ o, C.charge o) := by
  have h := C.overhead_credit (by omega) hf hs hw
  have h0 := C.direct_credit hn hf
  have h1 := C.rank_supplied
  have h2 := C.charge_sum (by omega) hf
  rw [C.wires_overhead]
  omega

end FourierEndpoint.WireNetwork.Net
