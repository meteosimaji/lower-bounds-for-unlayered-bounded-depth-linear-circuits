import WireSplice
import WireRowBudget

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (C : Net K I O V d)

section

variable [Fintype V]

def Reduced : Prop :=
  ∀ v, 2 ≤ C.forward.degree univ v ∧ 2 ≤ C.backward.degree univ v ∧
    5 ≤ C.forward.degree univ v + C.backward.degree univ v

theorem Reduced.reversed {C : Net K I O V d} (h : C.Reduced) : C.reversed.Reduced :=
  fun v => ⟨(h v).2.1, (h v).1, (h v).2.2.trans_eq (Nat.add_comm _ _)⟩

def internalCount : ℕ := ∑ v, (C.forward.parents univ v).card

def toOutputs : ℕ := ∑ o, nnz (C.sink o)

omit [Fintype I] [Fintype O] in
theorem reverse_internal : C.reversed.internalCount = C.internalCount := by
  simp only [internalCount,Side.parents,card_filter]
  rw [sum_comm]
  rfl

omit [Fintype I] in
theorem toOutputs_eq : C.toOutputs = ∑ v, nnz (C.backward.external v) := by
  simp only [toOutputs,nnz,nz,card_filter]
  rw [sum_comm]
  rfl

omit [Fintype V] in
theorem reverse_bypass : C.reversed.bypass = C.bypass := by
  simp only [bypass,nnz,nz,card_filter]
  rw [sum_comm]
  rfl

theorem wires_partition :
    C.wires univ = C.bypass + C.toOutputs + C.reversed.toOutputs + C.internalCount := by
  rw [wires, C.toOutputs_eq, C.reversed.toOutputs_eq, inside]
  simp only [Side.degree,sum_add_distrib,internalCount]
  change C.bypass + ((_ + _) + _) = C.bypass + _ +
    (∑ v, nnz (C.forward.external v)) + _
  omega

omit [Fintype I] [Fintype O] in
theorem internal_count_limit : 2 * C.internalCount + Fintype.card V ≤
    Fintype.card V * Fintype.card V := by
  classical
  have lev (v : V) : (C.forward.parents univ v).card + (C.backward.parents univ v).card + 1
      ≤ Fintype.card V := by
    have hd : Disjoint (C.forward.parents univ v) (C.backward.parents univ v) := by
      apply disjoint_left.mpr
      intro w hw hw'
      exact (C.forward.earlier v w (mem_filter.mp hw).2).not_ge
        (C.forward.earlier w v (mem_filter.mp hw').2).le
    have sub : C.forward.parents univ v ∪ C.backward.parents univ v ⊆ univ.erase v := by
      intro w hw
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      simp [Side.parents,Side.no_loop] at hw
    have hh := card_le_card sub
    rw [card_union_of_disjoint hd,card_erase_of_mem (mem_univ _),card_univ] at hh
    have : Nonempty V := ⟨v⟩
    have := Fintype.card_pos (α:=V)
    omega
  have le := sum_le_sum (s:=univ) fun v _ => lev v
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at le
  change C.internalCount + C.reversed.internalCount + _ ≤ _ at le
  rw [C.reverse_internal, ← two_mul] at le
  exact le

theorem Reduced.count {C : Net K I O V d} (h : C.Reduced) : C.activeCount = Fintype.card V := by
  have pos (v : V) : 0 < C.forward.degree univ v := lt_of_lt_of_le (by decide) (h v).1
  simp [activeCount,pos]

theorem Reduced.budget {C : Net K I O V d} (h : C.Reduced) :
    5 * Fintype.card V + C.bypass ≤ C.wires univ + C.internalCount := by
  have le := sum_le_sum (s:=univ) fun v _ => (h v).2.2
  simp only [Side.degree,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at le
  rw [C.wires_partition,C.toOutputs_eq,C.reversed.toOutputs_eq]
  change Fintype.card V * 5 ≤ (∑ v, nnz (C.forward.external v)) + C.internalCount +
    ((∑ v, nnz (C.backward.external v)) + C.reversed.internalCount) at le
  rw [C.reverse_internal] at le
  change _ ≤ C.bypass + _ + (∑ v, nnz (C.forward.external v)) + _ + _
  omega

theorem Reduced.direct_rank {C : Net K I O V d} (h : C.Reduced) :
    (C.transfer univ).rank ≤ Fintype.card V + C.bypass := by
  rw [← h.count]
  refine C.rank_active.trans (Nat.add_le_add_left ?_ _)
  rw [bypass,directRows,card_filter]
  exact sum_le_sum fun o _ => by split <;> omega

end

theorem reduce (U : Finset V) :
    ∃ (W : Type) (_ : Fintype W) (B : Net K I O W d), B.Reduced ∧
      B.transfer univ = C.transfer U ∧ B.wires univ ≤ C.wires U := by
  classical
  induction U using Finset.strongInductionOn generalizing C with
  | _ U ih =>
    by_cases h : (C.restrictActive U).Reduced
    · exact ⟨↥U,inferInstance,_,h,C.restrictActive_transfer U,(C.restrictActive_wires U).le⟩
    unfold Reduced at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    rw [C.restrictActive_degree] at hv
    have e : (C.restrictActive U).backward.degree univ v = C.backward.degree U v.val :=
      C.reversed.restrictActive_degree U v
    rw [e] at hv
    have cheap : C.backward.degree U v.val * C.forward.degree U v.val ≤
        C.backward.degree U v.val + C.forward.degree U v.val := by
      generalize C.backward.degree U v.val = x, C.forward.degree U v.val = y at hv ⊢
      by_cases hx : 2 ≤ x
      · by_cases hy : 2 ≤ y
        · have := hv hy hx
          have hx' : x = 2 := by omega
          have hy' : y = 2 := by omega
          rw [hx',hy']
        interval_cases y <;> simp
      interval_cases x <;> simp
    obtain ⟨W,inst,B,hB,hM,hS⟩ := ih (U.erase v.val) (erase_ssubset v.2) (C.splice v.val)
    exact ⟨W,inst,B,hB,hM.trans (C.splice_transfer v.2),hS.trans (C.splice_cheaper v.2 cheap)⟩

end FourierEndpoint.WireNetwork.Net
