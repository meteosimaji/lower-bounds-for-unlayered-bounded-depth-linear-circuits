import WireLargeSignals
import WireReduced

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    [Fintype O] {d : ℕ} (C : Net K I O V d)

def sourceToInternal : ℕ := ∑ v, nnz (C.forward.external v)

omit [Fintype O] in
theorem terminal_reverse : C.reversed.toOutputs = C.sourceToInternal := by
  exact C.reversed.toOutputs_eq

theorem incoming_split :
    ∑ o, C.incoming o = C.bypass + C.toOutputs :=
  sum_add_distrib

theorem degree_split :
    C.wires univ = (∑ o, C.incoming o) + ∑ v, C.forward.degree univ v := by
  rw [← C.degree_sum,Fintype.sum_sum_type]
  simp only [C.degree_output,C.degree_inside,incoming]

omit [Fintype O] in
theorem large_cost (m : ℕ) :
    (m+1)*(C.largeSignals (m+2)).card + C.supplied.card + m*C.sourceToInternal ≤
      (m+1) * ∑ v, C.forward.degree univ v := by
  rw [largeSignals,supplied,sourceToInternal,card_filter,card_filter,mul_sum,mul_sum,
    mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have h : (C.forward.parents univ v).card = 0 →
      nnz (C.forward.signal univ v) ≤ nnz (C.forward.external v) := by
    intro h0
    have hn := C.forward.nnz_step univ v
    rwa [card_eq_zero.mp h0,sum_empty,add_zero] at hn
  unfold Side.degree
  rw [mul_add (m+1),add_mul m 1 (nnz (C.forward.external v)),one_mul]
  by_cases he : (C.forward.parents univ v).card = 0
  · have hx := h he
    rw [he,mul_zero,add_zero]
    split_ifs <;> omega
  have h1 : m + 1 ≤ (m+1) * (C.forward.parents univ v).card :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)
  split_ifs <;> omega

theorem terminal_lower (hn : 5 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 5)
    (hr : (C.transfer univ).rank = Fintype.card O)
    (hw : C.wires univ < 5 * Fintype.card O) :
    Fintype.card I + 5 * Fintype.card O ≤ C.wires univ + 5 + C.toOutputs := by
  have hb := C.bypass_bound hn hf hs hr hw
  have hf' := C.charge_sum (by omega) hf
  rw [C.incoming_split] at hf'
  omega

end FourierEndpoint.WireNetwork.Net
