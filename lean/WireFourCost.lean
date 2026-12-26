import WireTerminal

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I] [Fintype O] [Fintype V]
    (C : Net K I O V d)

theorem saving_sum (hd : ∀ o i, C.transfer univ o i ≠ 0)
    (hu : UniquePartner (C.transfer univ)) :
    (∑ v, C.saving v) ≤ 2 * Fintype.card V := by
  simpa only [sum_const,card_univ,smul_eq_mul,Nat.mul_comm] using
    sum_le_sum (s:=univ) fun v _ => (C.save_two hd hu v).1

theorem saving_full (hd : ∀ o i, C.transfer univ o i ≠ 0)
    (hu : UniquePartner (C.transfer univ))
    (he : (∑ v, C.saving v) = 2 * Fintype.card V) (v : V) :
    ∀ i, C.forward.signal univ v i ≠ 0 := by
  apply (C.save_two hd hu v).2
  by_contra hn
  have lt := sum_lt_sum (s:=univ) (f:=C.saving) (g:=fun _ => 2)
    (fun w _ => (C.save_two hd hu w).1)
    ⟨v,mem_univ _,lt_of_le_of_ne (C.save_two hd hu v).1 hn⟩
  rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at lt
  omega

theorem savings_strict (ht : 2 ≤ Fintype.card V)
    (hd : ∀ o i, C.transfer univ o i ≠ 0) (hu : UniquePartner (C.transfer univ))
    (hv : UniquePartner (C.reversed.transfer univ)) :
    (∑ v, C.saving v) + (∑ v, C.reversed.saving v) < 4 * Fintype.card V := by
  classical
  have hd' : ∀ o i, C.reversed.transfer univ o i ≠ 0 := by
    rw [C.reversed_transfer]
    exact fun i o => hd o i
  have h₁ := C.saving_sum hd hu
  have h₂ := C.reversed.saving_sum hd' hv
  by_contra! h
  have he : (∑ v, C.saving v) = 2 * Fintype.card V := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp ht
  obtain ⟨v,_,first⟩ := exists_min_image univ C.forward.level univ_nonempty
  have ext (i : I) : C.forward.external v i ≠ 0 := by
    have hs := C.saving_full hd hu he v i
    have zero (w : V) (hw : w ∈ univ) : C.forward.edge v w * C.forward.signal univ w i = 0 := by
      by_cases hw' : C.forward.edge v w = 0
      · rw [hw',zero_mul]
      exact False.elim ((C.forward.earlier _ _ hw').not_ge (first w hw))
    rwa [C.forward.signal_eq,sum_eq_zero zero,add_zero] at hs
  obtain ⟨w,ne⟩ := exists_ne v
  have zero : C.reversed.saving w = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := C.reversed.saving_pos (Nat.pos_of_ne_zero hn)
    obtain ⟨one,_,hw,_⟩ := C.reversed.mem_singleUses hi
    exact ne (card_le_one.mp one.le _ ((mem_nz ..).mpr hw) _ ((mem_nz ..).mpr (ext i)))
  have lt := sum_lt_sum (s:=univ) (f:=C.reversed.saving) (g:=fun _ => 2)
    (fun x _ => (C.reversed.save_two hd' hv x).1)
    ⟨w,mem_univ _,by omega⟩
  rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at lt
  omega

theorem saving_layered (hn : 4 ≤ Fintype.card I) (hd : ∀ o i, C.transfer univ o i ≠ 0)
    (hu : UniquePartner (C.transfer univ)) (red : C.Reduced) (he : C.internalCount = 0) :
    (∑ v, C.saving v) + 2 * Fintype.card V ≤ C.reversed.toOutputs := by
  have cost (v : V) : C.saving v + 2 ≤ nnz (C.forward.external v) := by
    have zero : (C.forward.parents univ v).card = 0 :=
      Nat.eq_zero_of_le_zero (le_trans
        (single_le_sum (f:=fun w => (C.forward.parents univ w).card)
          (fun _ _ => Nat.zero_le _) (mem_univ v)) he.le)
    have eq : C.forward.signal univ v = C.forward.external v := by
      ext i
      rw [C.forward.signal_eq]
      have z (w : V) (hw : w ∈ univ) :
          C.forward.edge v w * C.forward.signal univ w i = 0 := by
        by_cases h : C.forward.edge v w = 0
        · rw [h,zero_mul]
        have hp : 0 < (C.forward.parents univ v).card :=
          card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,h⟩⟩
        omega
      rw [sum_eq_zero z,add_zero]
    obtain ⟨le,full⟩ := C.save_two hd hu v
    by_cases h2 : C.saving v = 2
    · have hf := full h2
      rw [eq] at hf
      simpa [h2,nnz,nz,hf] using hn
    by_cases h1 : 0 < C.saving v
    · obtain ⟨o,ho⟩ := C.saving_pos h1
      obtain ⟨one,b,hv,_⟩ := C.mem_singleUses ho
      obtain ⟨w,hw,_,hc⟩ := C.single_signal one
      have wv : w = v := card_le_one.mp one.le _ ((mem_nz ..).mpr hw) _ ((mem_nz ..).mpr hv)
      have dense : nnz (C.transfer univ o) = Fintype.card I := by simp [nnz,nz,hd]
      rw [wv,eq,dense] at hc
      omega
    have ha := (red v).1
    rw [Side.degree,zero] at ha
    omega
  have le := sum_le_sum (s:=univ) fun v _ => cost v
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at le
  rw [C.reversed.toOutputs_eq]
  exact le


theorem two_sided_cost (hi : 4 ≤ Fintype.card I) (ho : 4 ≤ Fintype.card O)
    (hd : ∀ o i, C.transfer univ o i ≠ 0) :
    4*Fintype.card I + 4*Fintype.card O + 2*C.internalCount ≤
      2*C.wires univ + (∑ v, C.saving v) + (∑ v, C.reversed.saving v) := by
  have a := C.saving_bound hi hd
  have b := C.reversed.saving_bound ho (by
    rw [C.reversed_transfer]
    exact fun i o => hd o i)
  rw [C.reverse_bypass] at b
  rw [C.wires_partition]
  omega

theorem small_cost_reduced (hi : 4 ≤ Fintype.card I) (ho : 4 ≤ Fintype.card O)
    (hd : ∀ o i, C.transfer univ o i ≠ 0)
    (hu : UniquePartner (C.transfer univ)) (hv : UniquePartner (C.transfer univ).transpose)
    (hr : 4 ≤ (C.transfer univ).rank) (red : C.Reduced) :
    14 ≤ C.wires univ := by
  classical
  have : Nonempty O := Fintype.card_pos_iff.mp (by omega)
  have ht := C.support_rank (Fintype.card I) (by omega) (fun o => by simp [nnz,nz,hd])
  rw [red.count] at ht
  rw [← C.reversed_transfer] at hv
  have hd' : ∀ i o, C.reversed.transfer univ i o ≠ 0 := by
    rw [C.reversed_transfer]
    exact fun i o => hd o i
  have cost := C.two_sided_cost hi ho hd
  have a := C.saving_sum hd hu
  have b := C.reversed.saving_sum hd' hv
  have budget := red.budget
  have direct := red.direct_rank
  by_contra! low
  have many : 2 ≤ Fintype.card V := by omega
  have lt := C.savings_strict many hd hu hv
  have zero : C.internalCount = 0 := by omega
  have x := C.saving_layered hi hd hu red zero
  have y := C.reversed.saving_layered ho hd' hv red.reversed (C.reverse_internal.trans zero)
  change _ + _ ≤ C.toOutputs at y
  have w := C.wires_partition
  omega

theorem small_cost (hi : 4 ≤ Fintype.card I) (ho : 4 ≤ Fintype.card O)
    (hd : ∀ o i, C.transfer univ o i ≠ 0)
    (hu : UniquePartner (C.transfer univ)) (hv : UniquePartner (C.transfer univ).transpose)
    (hr : 4 ≤ (C.transfer univ).rank) : 14 ≤ C.wires univ := by
  obtain ⟨W,_,B,red,tr,le⟩ := C.reduce univ
  rw [← tr] at hd hu hv hr
  exact (B.small_cost_reduced hi ho hd hu hv hr red).trans le

end FourierEndpoint.WireNetwork.Net
