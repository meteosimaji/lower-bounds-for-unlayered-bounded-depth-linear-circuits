import WireEndpointCharge

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    [Fintype O] {d L : ℕ} (C : Net K I O V d)

def largeSignals (L : ℕ) : Finset V :=
  univ.filter fun v => L ≤ nnz (C.forward.signal univ v)

omit [Fintype O] in
theorem low_neighbor (hL : 2*L ≤ Fintype.card I) {o : O}
    (hf : Fintype.card I ≤ nnz (C.transfer univ o))
    (hd : nnz (C.direct o) = 0) (ht : C.charge o = 0)
    {v : V} (hv : C.sink o v ≠ 0) (hsmall : v ∉ C.largeSignals L) :
    (C.nearSignals (C.largeSignals L) (L-1) o).Nonempty := by
  classical
  have hz (i : I) : C.direct o i = 0 := by
    by_contra ne
    exact (card_pos.mpr ⟨i,(mem_nz ..).mpr ne⟩).ne' hd
  have hx : nnz (C.forward.signal univ v) < L :=
    lt_of_not_ge (fun h => hsmall (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hq : nnz (C.sink o) ≤ 2 := by
    unfold charge incoming at ht
    split_ifs at ht <;> omega
  have hv' : v ∈ nz (C.sink o) := (mem_nz ..).mpr hv
  have hw : ((nz (C.sink o)).erase v).card = 1 := by
    have hc : nnz (C.sink o) = ((nz (C.sink o)).erase v).card + 1 :=
      (card_erase_add_one hv').symm
    by_contra he
    have h1 := (hf.trans (C.live_inputs o))
    have hi : nz (C.sink o) = {v} := by
      rw [← insert_erase hv',card_eq_zero.mp (show ((nz (C.sink o)).erase v).card = 0 by omega)]
      simp
    have heq : C.forward.supportOf {v} = nz (C.forward.signal univ v) := by
      ext i
      simp [Side.mem_supportOf,mem_nz]
    rw [hi,heq] at h1
    unfold nnz at hx
    omega
  obtain ⟨w,hw⟩ := card_eq_one.mp hw
  have hws := (mem_nz ..).mp (mem_erase.mp (show w ∈ (nz (C.sink o)).erase v from
    hw.symm ▸ mem_singleton_self w)).2
  have he : ∀ i, C.transfer univ o i =
      C.sink o v * C.forward.signal univ v i +
        C.sink o w * C.forward.signal univ w i := by
    intro i
    rw [transfer,Matrix.of_apply,hz,zero_add,← sum_subset (subset_univ (nz (C.sink o))),
      ← add_sum_erase _ _ hv',hw,sum_singleton]
    intro u _ hu
    rw [not_not.mp (mt (mem_nz ..).mpr hu),zero_mul]
  have hl : w ∈ C.largeSignals L := by
    by_contra hn
    have h : nnz (C.forward.signal univ w) < L :=
      lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))
    have sub : nz (C.transfer univ o) ⊆
        nz (C.forward.signal univ v) ∪ nz (C.forward.signal univ w) := by
      intro i hi
      rw [mem_union,mem_nz,mem_nz]
      by_contra! hi'
      exact (mem_nz ..).mp hi (by rw [he,hi'.1,hi'.2,mul_zero,mul_zero,zero_add])
    have hb := hf.trans ((card_le_card sub).trans (card_union_le _ _))
    unfold nnz at hx h
    omega
  refine ⟨w,(C.mem_nearSignals ..).mpr ⟨hl,C.sink o w,hws,
    nz (C.forward.signal univ v),Nat.le_sub_one_of_lt hx,?_⟩⟩
  intro i hi
  rw [he,not_not.mp (mt (mem_nz ..).mpr hi),mul_zero,zero_add]


open scoped Classical

noncomputable def exceptionalRows (L : ℕ) : Finset O :=
  univ.filter fun o => nnz (C.direct o) ≠ 0 ∨ C.charge o ≠ 0 ∨
    (C.nearSignals (C.largeSignals L) (L-1) o).Nonempty

theorem exceptional_card {r : ℕ} (hl : L-1+(L-1) < r)
    (hs : RowDistance (C.transfer univ) r) :
    (C.exceptionalRows L).card ≤ C.directRows + (∑ o, C.charge o) + (C.largeSignals L).card := by
  refine le_trans ?_ (Nat.add_le_add_left (C.near_count univ (C.largeSignals L) hl hs) _)
  rw [exceptionalRows,card_filter,directRows,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro o _
  simp only [← card_pos]
  split_ifs <;> omega

theorem rank_large (hL : 2*L ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o)) :
    (C.transfer univ).rank ≤ (C.largeSignals L).card + (C.exceptionalRows L).card := by
  let g : ↥(C.largeSignals L) ⊕ ↥(C.exceptionalRows L) → I → K :=
    Sum.elim (fun v => C.forward.signal univ v.val) (fun o => C.transfer univ o.val)
  let W := Submodule.span K (Set.range g)
  have sub : Submodule.span K (Set.range (C.transfer univ).row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨o,rfl⟩
    by_cases ho : o ∈ C.exceptionalRows L
    · exact Submodule.subset_span ⟨.inr ⟨o,ho⟩,rfl⟩
    have hh := mt (mem_filter.mpr ∘ And.intro (mem_univ o)) ho
    obtain ⟨hd,ht,hn⟩ := by
      simpa only [not_or,not_not] using hh
    have hz (i : I) : C.direct o i = 0 := by
      by_contra ne
      exact (card_pos.mpr ⟨i,(mem_nz ..).mpr ne⟩).ne' hd
    have eq : (C.transfer univ).row o =
        ∑ v, C.sink o v • C.forward.signal univ v := by
      ext i
      simp [transfer,hz]
    rw [eq]
    refine Submodule.sum_mem W (fun v _ => ?_)
    by_cases he : C.sink o v = 0
    · rw [he,zero_smul]
      exact W.zero_mem
    have hv : v ∈ C.largeSignals L :=
      Classical.byContradiction fun h => hn (C.low_neighbor hL (hf o) hd ht he h)
    exact W.smul_mem _ (Submodule.subset_span ⟨.inl ⟨v,hv⟩,rfl⟩)
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card (R:=K) g).trans
    (by simp only [Fintype.card_sum,Fintype.card_coe]; exact le_rfl))

theorem large_lower (hL : 2*L ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    {r : ℕ} (hl : L-1+(L-1) < r)
    (hs : RowDistance (C.transfer univ) r) :
    (C.transfer univ).rank ≤ 2 * (C.largeSignals L).card + C.directRows + ∑ o, C.charge o := by
  have a := C.rank_large hL hf
  have b := C.exceptional_card hl hs
  omega

end FourierEndpoint.WireNetwork.Net
