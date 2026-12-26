import WireSparseDecode

open Finset

namespace FourierEndpoint.WireNetwork.Net

open SparseRows
open scoped Classical

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    [Fintype O] {d j l : ℕ} (C : Net K I O V d)

noncomputable def nearLarge (j l : ℕ) : Finset V :=
  (C.largeSignals (l+1)).filter fun v =>
    Near (C.transfer univ) j l (C.forward.signal univ v)

def irregular : Finset O :=
  univ.filter fun o => nnz (C.direct o) ≠ 0 ∨ C.charge o ≠ 0

theorem irregular_bound : C.irregular.card ≤ C.directRows + ∑ o, C.charge o := by
  rw [irregular,card_filter,directRows,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro o _
  split_ifs <;> omega

theorem frontier_row (hu : RowUncertainty (C.transfer univ))
    (hl : (2*j+3)*(2*l) < Fintype.card I) (W : Submodule K (I → K))
    (raw : ∀ v ∈ C.largeSignals (l+1) \ C.nearLarge j l, C.forward.signal univ v ∈ W)
    (decoded : ∀ v ∈ C.nearLarge (j+1) l,
      decode (C.transfer univ) (j+1) l (C.forward.signal univ v) ∈ W)
    {o : O} (ho : o ∉ C.irregular) :
    C.transfer univ o ∈ W := by
  have hz : nnz (C.direct o) = 0 ∧ C.charge o = 0 := by
    simpa only [irregular,mem_filter,mem_univ,true_and,not_or,not_not] using ho
  have hd (i : I) : C.direct o i = 0 := by
    by_contra ne
    exact (card_pos.mpr ⟨i,(mem_nz ..).mpr ne⟩).ne' hz.1
  have hb : nnz (C.sink o) ≤ 2 := by
    have h := hz.2
    unfold charge incoming at h
    split_ifs at h <;> omega
  let f := C.forward.signal univ
  let M := C.transfer univ
  have he : C.transfer univ o = ∑ v ∈ nz (C.sink o), C.sink o v • f v := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,transfer,Matrix.of_apply,hd,zero_add]
    symm
    exact sum_filter_of_ne fun _ _ h => (ne_zero_and_ne_zero_of_mul h).1
  have local_decode (v : V) (hv : Near M (j+1) l (f v)) :
      decode M (j+1) l (f v) ∈ W := by
    by_cases hs : nnz (f v) ≤ l
    · rw [decode_small hs]
      exact W.zero_mem
    exact decoded v (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by change l+1 ≤ nnz (f v); omega⟩,hv⟩)
  by_cases h : ∃ v ∈ nz (C.sink o), Near M j l (f v)
  · obtain ⟨v,hv,hx⟩ := h
    rw [← add_sum_erase _ _ hv] at he
    rcases ((nz (C.sink o)).erase v).eq_empty_or_nonempty with hp|hp
    · rw [hp,sum_empty] at he
      have hn : Near M (j+1) l (0 : I → K) := near_small (by simp [nnz,nz])
      have eq := decode_pair (o:=o) (a:=C.sink o v) (b:=0) hu hl hx.step hn
        (by rwa [zero_smul])
      rw [zero_smul,add_zero] at eq
      exact eq.symm ▸ W.smul_mem _ (local_decode v hx.step)
    have hc := card_erase_add_one hv
    unfold nnz at hb
    have h1 := card_pos.mpr hp
    obtain ⟨w,hw⟩ := card_eq_one.mp (show ((nz (C.sink o)).erase v).card = 1 by omega)
    rw [hw,sum_singleton] at he
    have hw' := (mem_nz ..).mp (mem_erase.mp (show w ∈ (nz (C.sink o)).erase v from
      hw.symm ▸ mem_singleton_self w)).2
    have hy := hx.solve hw' he
    exact (decode_pair hu hl hx.step hy he).symm ▸ W.add_mem
      (W.smul_mem _ (local_decode v hx.step)) (W.smul_mem _ (local_decode w hy))
  rw [he]
  refine Submodule.sum_mem W fun v hv => W.smul_mem _ (raw v ?_)
  have hn : ¬ Near M j l (f v) := fun h' => h ⟨v,hv,h'⟩
  have hh : l+1 ≤ nnz (f v) :=
    Nat.lt_of_not_ge (mt near_small hn)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,fun h' => hn (mem_filter.mp h').2⟩


theorem frontier_step (hu : RowUncertainty (C.transfer univ))
    (hl : (2*j+3)*(2*l) < Fintype.card I) :
    (C.transfer univ).rank + (C.nearLarge j l).card ≤
      (C.largeSignals (l+1)).card + (C.nearLarge (j+1) l).card + C.irregular.card := by
  let A := C.largeSignals (l+1) \ C.nearLarge j l
  let B := C.nearLarge (j+1) l
  let f : ↥A ⊕ ↥B ⊕ ↥C.irregular → I → K :=
    Sum.elim (fun v => C.forward.signal univ v.val) (Sum.elim
      (fun v => decode (C.transfer univ) (j+1) l (C.forward.signal univ v.val))
      (fun o => C.transfer univ o.val))
  let W := Submodule.span K (Set.range f)
  have sub : Submodule.span K (Set.range (C.transfer univ).row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨o,rfl⟩
    by_cases ho : o ∈ C.irregular
    · exact Submodule.subset_span ⟨.inr (.inr ⟨o,ho⟩),rfl⟩
    exact C.frontier_row hu hl W (fun v hv => Submodule.subset_span ⟨.inl ⟨v,hv⟩,rfl⟩)
      (fun v hv => Submodule.subset_span ⟨.inr (.inl ⟨v,hv⟩),rfl⟩) ho
  have hb := (Submodule.finrank_mono sub).trans (finrank_range_le_card (R:=K) f)
  simp only [Fintype.card_sum,Fintype.card_coe,A,B] at hb
  have hc := card_sdiff_add_card_eq_card (show C.nearLarge j l ⊆ C.largeSignals (l+1) from
    filter_subset _ _)
  rw [Matrix.rank_eq_finrank_span_row]
  omega

theorem frontier_total (hu : RowUncertainty (C.transfer univ))
    {q : ℕ} (hl : (2*q+1)*(2*l) < Fintype.card I) :
    q*(C.transfer univ).rank ≤ (q+1)*(C.largeSignals (l+1)).card +
      q*(C.directRows + ∑ o, C.charge o) := by
  have h : ∀ j ≤ q, j*(C.transfer univ).rank ≤ j*(C.largeSignals (l+1)).card +
      (C.nearLarge j l).card + j*C.irregular.card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hs := C.frontier_step hu (lt_of_le_of_lt
        (Nat.mul_le_mul_right (2*l) (show 2*j+3 ≤ 2*q+1 by omega)) hl)
      specialize ih (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
      omega
  have he := Nat.mul_le_mul_left q C.irregular_bound
  have hk := card_le_card (show C.nearLarge q l ⊆ C.largeSignals (l+1) from filter_subset _ _)
  have hh := h q le_rfl
  rw [add_mul,one_mul]
  omega

end FourierEndpoint.WireNetwork.Net
