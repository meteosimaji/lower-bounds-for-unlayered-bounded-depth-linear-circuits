import WireLightCharge
import WireSeries

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    [Fintype O] {d : ℕ} (C : Net K I O V d)

def supplied : Finset V :=
  univ.filter fun v => nnz (C.forward.external v) ≠ 0

theorem rank_supplied :
    (C.transfer univ).rank ≤ C.supplied.card + C.directRows := by
  let B := univ.filter fun v => nnz (C.forward.external v) ≠ 0
  let A := univ.filter fun o => nnz (C.direct o) ≠ 0
  let g : ↥B ⊕ ↥A → I → K :=
    Sum.elim (fun v => C.forward.external v.val) (fun o => C.direct o.val)
  let W := Submodule.span K (Set.range g)
  have hf (v : V) : C.forward.external v ∈ W := by
    by_cases h : v ∈ B
    · exact Submodule.subset_span ⟨.inl ⟨v,h⟩,rfl⟩
    have hv : C.forward.external v = 0 := by
      ext i
      by_contra he
      exact h (mem_filter.mpr ⟨mem_univ _, (card_pos.mpr ⟨i,(mem_nz ..).mpr he⟩).ne'⟩)
    rw [hv]
    exact W.zero_mem
  have hd (o : O) : C.direct o ∈ W := by
    by_cases h : o ∈ A
    · exact Submodule.subset_span ⟨.inr ⟨o,h⟩,rfl⟩
    have he : C.direct o = 0 := by
      ext i
      by_contra hn
      exact h (mem_filter.mpr ⟨mem_univ _,(card_pos.mpr ⟨i,(mem_nz ..).mpr hn⟩).ne'⟩)
    rw [he]
    exact W.zero_mem
  have sub : Submodule.span K (Set.range (C.transfer univ).row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨o,rfl⟩
    have eq : (C.transfer univ).row o =
        C.direct o + ∑ v, C.backward.signal univ v o • C.forward.external v := by
      ext i
      simp [C.transfer_eq_backward]
    rw [eq]
    exact W.add_mem (hd o) (Submodule.sum_mem W (fun v _ => W.smul_mem _ (hf v)))
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card (R:=K) g).trans
    (by simp only [Fintype.card_sum,Fintype.card_coe]; exact le_rfl))

theorem wires_overhead :
    C.wires univ = (∑ o, C.incoming o) + (C.supplied.card + ∑ v, C.forward.overhead v) := by
  rw [← C.degree_sum,Fintype.sum_sum_type]
  simp only [C.degree_output,C.degree_inside,C.forward.overhead_count,incoming,supplied]

theorem overhead_light (hn : 4 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 5) (hw : C.wires univ < 5 * Fintype.card O) :
    Fintype.card I + 2 * C.lightOutputs.card ≤ (∑ v, C.forward.overhead v) + 5 := by
  have h := C.twice_light hn hf hs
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

def charge (o : O) : ℕ :=
  C.incoming o + (if nnz (C.sink o) = 1 ∧ nnz (C.direct o) ≤ 1 then 1 else 0) -
    (2 + if nnz (C.direct o) ≠ 0 then 1 else 0)

omit [Fintype O] in
theorem no_sink_row (o : O) (h : nnz (C.sink o) = 0) :
    nnz (C.transfer univ o) ≤ nnz (C.direct o) := by
  classical
  have hs := C.live_inputs o
  rw [card_eq_zero.mp h] at hs
  simpa [Side.supportOf] using hs

theorem charge_sum (hn : 4 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o)) :
    2 * Fintype.card O + C.directRows + (∑ o, C.charge o) =
      (∑ o, C.incoming o) + C.lightOutputs.card := by
  rw [directRows,card_filter,lightOutputs,card_filter]
  rw [show 2*Fintype.card O = ∑ _ : O, 2 by simp [mul_comm],
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro o _
  have h : nnz (C.sink o) = 0 → Fintype.card I ≤ nnz (C.direct o) :=
    fun hs => (hf o).trans (C.no_sink_row o hs)
  unfold charge incoming
  split_ifs <;> omega

theorem charge_bound (hn : 4 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 5)
    (hr : (C.transfer univ).rank = Fintype.card O)
    (hw : C.wires univ < 5 * Fintype.card O) :
    Fintype.card I + 3 * Fintype.card O + C.lightOutputs.card +
      (∑ o, C.charge o) ≤ C.wires univ + 5 := by
  have h := C.overhead_light hn hf hs hw
  have h1 := C.rank_supplied
  have h2 := C.charge_sum hn hf
  rw [C.wires_overhead]
  omega

end FourierEndpoint.WireNetwork.Net
