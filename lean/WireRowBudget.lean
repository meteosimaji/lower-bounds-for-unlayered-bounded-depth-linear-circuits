import WireDense
import WirePrice

open Finset

namespace FourierEndpoint.WireNetwork

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I]
    [Fintype V] [Fintype O]

def RowDistance (M : Matrix O I K) (s : ℕ) : Prop :=
  ∀ o p, o ≠ p → ∀ c : K, s ≤ nnz (fun i => M o i - c * M p i)

namespace Net

variable (C : Net K I O V d)

theorem rank_active :
    (C.transfer univ).rank ≤ C.activeCount + C.directRows := by
  let B := univ.filter fun v => 0 < C.forward.degree univ v
  let A := univ.filter fun o => nnz (C.direct o) ≠ 0
  let g : ↥B ⊕ ↥A → I → K :=
    Sum.elim (fun v => C.forward.signal univ v.val) (fun o => C.direct o.val)
  let W := Submodule.span K (Set.range g)
  have hf (v : V) : C.forward.signal univ v ∈ W := by
    by_cases h : v ∈ B
    · exact Submodule.subset_span ⟨.inl ⟨v,h⟩,rfl⟩
    have hv : C.forward.signal univ v = 0 := by
      ext i
      by_contra he
      exact h (mem_filter.mpr ⟨mem_univ _, C.forward.signal_pos v
        (card_pos.mpr ⟨i,(mem_nz ..).mpr he⟩)⟩)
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
        C.direct o + ∑ v, C.sink o v • C.forward.signal univ v := by
      ext i
      simp [transfer]
    rw [eq]
    exact W.add_mem (hd o) (Submodule.sum_mem W (fun v _ => W.smul_mem _ (hf v)))
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card (R:=K) g).trans
    (by simp only [Fintype.card_sum,Fintype.card_coe]; exact le_rfl))

def incoming (o : O) : ℕ := nnz (C.direct o) + nnz (C.sink o)

theorem wires_incoming :
    C.wires univ = (∑ o, C.incoming o) + (C.activeCount + ∑ v, C.forward.excess v) := by
  rw [← C.degree_sum,Fintype.sum_sum_type]
  simp only [C.degree_output,C.degree_inside,C.forward.degree_count,incoming,activeCount]

omit [Fintype O] in
theorem live_inputs (o : O) :
    nnz (C.transfer univ o) ≤ nnz (C.direct o) + (C.forward.supportOf (nz (C.sink o))).card := by
  classical
  refine le_trans (card_le_card ?_)
    (card_union_le (nz (C.direct o)) (C.forward.supportOf (nz (C.sink o))))
  intro i hi
  rw [mem_nz,transfer,Matrix.of_apply] at hi
  by_cases he : C.direct o i = 0
  · rw [he,zero_add] at hi
    obtain ⟨v,_,hne⟩ := exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨hl,hr⟩ := ne_zero_and_ne_zero_of_mul hne
    exact mem_union_right _ (C.forward.mem_supportOf.mpr ⟨v,(mem_nz ..).mpr hl,hr⟩)
  · exact mem_union_left _ ((mem_nz ..).mpr he)

omit [Fintype O] in
theorem row_expansion (o : O) :
    nnz (C.transfer univ o) ≤ C.incoming o + ∑ v, C.forward.excess v := by
  classical
  have h := C.forward.support_expansion univ (by simp) (nz (C.sink o)) (subset_univ _)
  exact (C.live_inputs o).trans ((Nat.add_le_add_left h _).trans_eq (Nat.add_assoc ..).symm)

omit [Fintype O] in
theorem single_signal {o : O} (h : nnz (C.sink o) = 1) :
    ∃ v : V, C.sink o v ≠ 0 ∧
      (∀ i, C.transfer univ o i =
        C.direct o i + C.sink o v * C.forward.signal univ v i) ∧
      nnz (C.transfer univ o) ≤ nnz (C.direct o) + nnz (C.forward.signal univ v) := by
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  refine ⟨v,(mem_nz ..).mp (hv.symm ▸ mem_singleton_self v),?_,?_⟩
  · intro i
    rw [transfer,Matrix.of_apply,sum_eq_single v]
    · intro u _ ne
      have hz : C.sink o u = 0 := by
        by_contra hn
        have hu := (mem_nz ..).mpr hn
        rw [hv,mem_singleton] at hu
        exact ne hu
      rw [hz,zero_mul]
    · simp
  · have hs : C.forward.supportOf {v} = nz (C.forward.signal univ v) := by
      ext i
      simp [Side.mem_supportOf,mem_nz]
    have hh := C.live_inputs o
    rwa [hv,hs] at hh

def lightOutputs : Finset O :=
  univ.filter fun o => nnz (C.sink o) = 1 ∧ nnz (C.direct o) ≤ 1

theorem generator_of_light (hn : 3 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (o : ↥C.lightOutputs) :
    ∃ u : ↥(C.forward.generators (Fintype.card I - 1)), ∃ c : K, c ≠ 0 ∧
      ∀ i, C.direct o.val i = 0 → C.transfer univ o.val i = c * C.forward.signal univ u.val i := by
  obtain ⟨hs,hd⟩ := (mem_filter.mp o.property).2
  obtain ⟨v,hv,he,hnz⟩ := C.single_signal hs
  have hm : Fintype.card I - 1 ≤ nnz (C.forward.signal univ v) := by
    have h := hf o.val
    omega
  obtain ⟨u,hu,c,hc⟩ := C.forward.is_multiple _ (by omega) v hm
  have ne : c ≠ 0 := by
    intro hz
    rw [hc,hz,zero_smul] at hm
    simp [nnz,nz] at hm
    omega
  refine ⟨⟨u,hu⟩,C.sink o.val v*c,mul_ne_zero hv ne,?_⟩
  intro i hi
  rw [he,hi,zero_add,hc,Pi.smul_apply,smul_eq_mul,mul_assoc]

omit [Fintype O] in
theorem row_distance_le {o p : O} {u : I → K} {c c' : K} {r : ℕ}
    (hs : RowDistance (C.transfer univ) r) (hne : o ≠ p) (hp : c' ≠ 0)
    (he : ∀ i, C.direct o i = 0 → C.transfer univ o i = c * u i)
    (he' : ∀ i, C.direct p i = 0 → C.transfer univ p i = c' * u i) :
    r ≤ nnz (C.direct o) + nnz (C.direct p) := by
  classical
  refine (hs o p hne (c/c')).trans (le_trans (card_le_card ?_) (card_union_le _ _))
  intro i hi
  rw [mem_nz] at hi
  rw [mem_union,mem_nz,mem_nz]
  by_contra! h
  apply hi
  rw [he _ h.1,he' _ h.2,← mul_assoc,div_mul_cancel₀ _ hp,sub_self]

theorem count_light (hn : 3 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 3) :
    C.lightOutputs.card ≤ (C.forward.generators (Fintype.card I - 1)).card := by
  choose u c hc he using C.generator_of_light hn hf
  have inj : Function.Injective u := by
    intro x y eq
    apply Subtype.ext
    by_contra hn
    have a := he x
    rw [eq] at a
    have b := C.row_distance_le hs hn (hc y) a (he y)
    have hx := (mem_filter.mp x.property).2.2
    have hy := (mem_filter.mp y.property).2.2
    omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective u inj

theorem payment (hn : 3 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o)) :
    2*Fintype.card O + C.directRows ≤ (∑ o, C.incoming o) + C.lightOutputs.card := by
  rw [directRows,card_filter,lightOutputs,card_filter]
  rw [show 2*Fintype.card O = ∑ _ : O, 2 by simp [mul_comm],
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum (fun o _ => ?_)
  have h : nnz (C.sink o) = 0 → Fintype.card I ≤ nnz (C.direct o) := by
    intro he
    have h1 := (hf o).trans (C.live_inputs o)
    rw [card_eq_zero.mp he] at h1
    simpa [Side.supportOf] using h1
  unfold incoming
  split_ifs <;> omega

end Net

end FourierEndpoint.WireNetwork
