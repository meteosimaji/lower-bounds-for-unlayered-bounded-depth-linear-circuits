import WireReduced

open Finset
open scoped Classical

namespace FourierEndpoint.WireNetwork

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I] [Fintype O] [Fintype V]

def CloseRows (M : Matrix O I K) (o p : O) : Prop :=
  o ≠ p ∧ ∃ c : K, nnz (fun i => M o i - c * M p i) ≤ 2

def UniquePartner (M : Matrix O I K) : Prop :=
  RowDistance M 2 ∧ ∀ o p q, CloseRows M o p → CloseRows M o q → p = q

namespace Net

variable (C : Net K I O V d)

def singleUses (v : V) : Finset O := C.lightOutputs.filter fun o => C.sink o v ≠ 0

def saving (v : V) : ℕ := ∑ o ∈ C.singleUses v, (2 - nnz (C.direct o))

theorem mem_singleUses {v : V} {o : O} (ho : o ∈ C.singleUses v) :
    nnz (C.sink o) = 1 ∧ nnz (C.direct o) ≤ 1 ∧ C.sink o v ≠ 0 ∧
    ∀ i, C.transfer univ o i = C.direct o i + C.sink o v * C.forward.signal univ v i := by
  obtain ⟨h,hv⟩ := mem_filter.mp ho
  obtain ⟨hs,hd⟩ := (mem_filter.mp h).2
  obtain ⟨w,hw,he,_⟩ := C.single_signal hs
  have eq : v = w := card_le_one.mp hs.le _ ((mem_nz ..).mpr hv) _ ((mem_nz ..).mpr hw)
  exact ⟨hs,hd,hv,eq.symm ▸ he⟩

theorem single_close {v : V} {o p : O} (ho : o ∈ C.singleUses v)
    (hp : p ∈ C.singleUses v) (hne : o ≠ p) :
    CloseRows (C.transfer univ) o p ∧
      nnz (fun i => C.transfer univ o i - C.sink o v / C.sink p v * C.transfer univ p i) ≤
        (nz (C.direct o) ∪ nz (C.direct p)).card := by
  classical
  obtain ⟨_,a,_,he⟩ := C.mem_singleUses ho
  obtain ⟨_,b,hb,hf⟩ := C.mem_singleUses hp
  have le : nnz (fun i => C.transfer univ o i - C.sink o v / C.sink p v * C.transfer univ p i)
      ≤ (nz (C.direct o) ∪ nz (C.direct p)).card := by
    apply card_le_card
    intro i hi
    rw [mem_union,mem_nz,mem_nz]
    by_contra! h
    apply (mem_nz ..).mp hi
    rw [he,hf,h.1,h.2,zero_add,zero_add,←mul_assoc,div_mul_cancel₀ _ hb,sub_self]
  exact ⟨⟨hne,_,le.trans ((card_union_le ..).trans (Nat.add_le_add a b))⟩, le⟩

theorem save_two (hd : ∀ o i, C.transfer univ o i ≠ 0)
    (hu : UniquePartner (C.transfer univ)) (v : V) :
    C.saving v ≤ 2 ∧ (C.saving v = 2 → ∀ i, C.forward.signal univ v i ≠ 0) := by
  classical
  by_cases h : (C.singleUses v).Nonempty
  · obtain ⟨o,ho⟩ := h
    obtain ⟨_,a,_,he⟩ := C.mem_singleUses ho
    by_cases hp : ∃ p ∈ C.singleUses v, o ≠ p
    · obtain ⟨p,hp,hne⟩ := hp
      obtain ⟨_,b,_,hf⟩ := C.mem_singleUses hp
      obtain ⟨hop,hs⟩ := C.single_close ho hp hne
      have eq : C.singleUses v = {o,p} := by
        ext q
        rw [mem_insert,mem_singleton]
        constructor
        · intro hq
          by_cases e : o = q
          · exact .inl e.symm
          exact .inr (hu.2 o q p (C.single_close ho hq e).1 hop)
        rintro (rfl|rfl) <;> assumption
      have low := (hu.1 o p hne _).trans hs
      have both := low.trans (card_union_le ..)
      change 2 ≤ nnz (C.direct o) + nnz (C.direct p) at both
      rw [saving,eq,sum_pair hne]
      refine ⟨by omega,?_⟩
      intro _ i e
      have u : i ∈ nz (C.direct o) := by
        apply (mem_nz ..).mpr
        simpa only [he,e,mul_zero,add_zero] using hd o i
      have w : i ∈ nz (C.direct p) := by
        apply (mem_nz ..).mpr
        simpa only [hf,e,mul_zero,add_zero] using hd p i
      have ha := card_union_add_card_inter (nz (C.direct o)) (nz (C.direct p))
      have hb := card_pos.mpr ⟨i,mem_inter.mpr ⟨u,w⟩⟩
      unfold nnz at a b
      omega
    · push Not at hp
      have eq : C.singleUses v = {o} :=
        eq_singleton_iff_unique_mem.mpr ⟨ho,fun p h => (hp p h).symm⟩
      rw [saving,eq,sum_singleton]
      refine ⟨Nat.sub_le _ _,?_⟩
      intro e i g
      have hp : 0 < nnz (C.direct o) :=
        card_pos.mpr ⟨i,(mem_nz ..).mpr (by simpa only [he,g,mul_zero,add_zero] using hd o i)⟩
      omega
  · simp [saving,not_nonempty_iff_eq_empty.mp h]

theorem saving_pos {v : V} (h : 0 < C.saving v) : (C.singleUses v).Nonempty := by
  by_contra he
  simp [saving,not_nonempty_iff_eq_empty.mp he] at h

theorem saving_bound (hn : 4 ≤ Fintype.card I) (hd : ∀ o i, C.transfer univ o i ≠ 0) :
    4 * Fintype.card O ≤ C.bypass + 2*C.toOutputs + ∑ v, C.saving v := by
  have point (o : O) : 4 ≤ nnz (C.direct o) + 2 * nnz (C.sink o) +
      ∑ v, if o ∈ C.singleUses v then 2 - nnz (C.direct o) else 0 := by
    by_cases h0 : nnz (C.sink o) = 0
    · have h := C.live_inputs o
      rw [card_eq_zero.mp h0] at h
      have hf : nnz (C.transfer univ o) = Fintype.card I := by simp [nnz,nz,hd]
      simp [Side.supportOf,hf] at h
      omega
    by_cases cheap : nnz (C.direct o) + 2 * nnz (C.sink o) < 4
    · have one : nnz (C.sink o) = 1 := by omega
      obtain ⟨v,hv,_⟩ := C.single_signal one
      have hmem : o ∈ C.singleUses v :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,one,by omega⟩,hv⟩
      have le := single_le_sum (f:=fun v =>
        if o ∈ C.singleUses v then 2 - nnz (C.direct o) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ v)
      rw [ite_eq_left hmem] at le
      omega
    omega
  have le := sum_le_sum (s:=univ) fun o _ => point o
  simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,←mul_sum] at le
  rw [sum_comm] at le
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter] at le
  rw [Nat.mul_comm 4]
  exact le

end Net
end FourierEndpoint.WireNetwork
