import WireSeparated

open Finset

namespace FourierEndpoint.WireNetwork

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I]
    [Fintype V] [Fintype O]

namespace Net

variable (C : Net K I O V d)

theorem one_active (h : C.activeCount = 1) :
    ∃ v : V, (∀ o i, C.transfer univ o i =
      C.direct o i + C.sink o v * C.forward.signal univ v i) ∧
      (∑ o, C.incoming o) + nnz (C.forward.signal univ v) ≤ C.wires univ := by
  classical
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  have ho (w : V) (hw : w ≠ v) (i : I) : C.forward.signal univ w i = 0 := by
    by_contra he
    have h1 := C.forward.signal_pos w (card_pos.mpr ⟨i,(mem_nz ..).mpr he⟩)
    exact hw (mem_singleton.mp (hv ▸ mem_filter.mpr ⟨mem_univ _,h1⟩ :
      w ∈ ({v} : Finset V)))
  refine ⟨v,?_,?_⟩
  · intro o i
    rw [transfer,Matrix.of_apply,sum_eq_single v]
    · intro w _ ne
      rw [ho w ne, mul_zero]
    · simp
  · have exp := C.forward.support_expansion univ (by simp) {v} (subset_univ _)
    have he : C.forward.supportOf {v} = nz (C.forward.signal univ v) := by
      ext i
      simp [Side.mem_supportOf,mem_nz]
    rw [he,card_singleton] at exp
    rw [C.wires_incoming,h]
    exact Nat.add_le_add_left exp _

omit [Fintype O] in
theorem one_row {v : V}
    (hf : ∀ o i, C.transfer univ o i ≠ 0)
    (he : ∀ o i, C.transfer univ o i = C.direct o i + C.sink o v * C.forward.signal univ v i)
    (o : O) :
    Fintype.card I ≤ nnz (C.direct o) + (if C.sink o v = 0 then 0 else
      nnz (C.forward.signal univ v)) := by
  classical
  split
  · rename_i hz
    have hn (i : I) : C.direct o i ≠ 0 := by
      simpa only [he,hz,zero_mul,add_zero] using hf o i
    simp [nnz,nz,hn]
  · rw [← card_univ]
    refine le_trans (card_le_card ?_) (card_union_le (nz (C.direct o)) (nz (C.forward.signal univ v)))
    intro i _
    rw [mem_union,mem_nz,mem_nz]
    by_contra! g
    exact hf o i (by rw [he,g.1,g.2,mul_zero,add_zero])

omit [Fintype O] in
theorem compact_row {v : V} (hn : 3 ≤ Fintype.card I)
    (hf : ∀ o i, C.transfer univ o i ≠ 0)
    (he : ∀ o i, C.transfer univ o i = C.direct o i + C.sink o v * C.forward.signal univ v i)
    (o : O) (ho : C.incoming o ≤ 2) :
    C.sink o v ≠ 0 ∧ nnz (C.direct o) + 1 ≤ C.incoming o ∧
      Fintype.card I ≤ nnz (C.direct o) + nnz (C.forward.signal univ v) := by
  have h1 := C.one_row hf he o
  have hn0 : C.sink o v ≠ 0 := by
    intro hz
    rw [ite_eq_left hz] at h1
    unfold incoming at ho
    omega
  rw [ite_eq_right hn0] at h1
  exact ⟨hn0,Nat.add_le_add_left (card_pos.mpr ⟨v,(mem_nz ..).mpr hn0⟩) _,h1⟩

theorem one_active_lower {v : V} (hn : 3 ≤ Fintype.card I) (hN : Fintype.card I = Fintype.card O)
    (hf : ∀ o i, C.transfer univ o i ≠ 0) (hs : RowDistance (C.transfer univ) 2)
    (he : ∀ o i, C.transfer univ o i = C.direct o i + C.sink o v * C.forward.signal univ v i) :
    3 * Fintype.card O ≤ (∑ o, C.incoming o) + nnz (C.forward.signal univ v) := by
  classical
  by_contra! hw
  have low : ∃ o, C.incoming o ≤ 2 := by
    by_contra! nh
    have h := sum_le_sum (s:=univ) (fun i _ => show 3 ≤ C.incoming i from nh i)
    rw [sum_const,card_univ,smul_eq_mul] at h
    omega
  obtain ⟨o,ho⟩ := low
  have l := C.compact_row hn hf he
  have eq (p : O) (i : I) (hi : C.direct p i = 0) :
      C.transfer univ p i = C.sink p v * C.forward.signal univ v i := by
    rw [he,hi,zero_add]
  have h2 (x : O) : 2 ≤ C.incoming x := by
    by_contra! nx
    obtain ⟨h1,h2,h3⟩ := l x (by omega)
    have hy : ∀ y ∈ univ.erase x, 3 ≤ C.incoming y := by
      intro y hy'
      by_contra! ny
      obtain ⟨_,g₂,_⟩ := l y (by omega)
      have hz := C.row_distance_le hs (mem_erase.mp hy').1 h1 (eq y) (eq x)
      omega
    have hy' := sum_le_sum hy
    rw [sum_const,card_erase_of_mem (mem_univ x),card_univ,smul_eq_mul] at hy'
    rw [← add_sum_erase univ _ (mem_univ x)] at hw
    omega
  have h3 := sum_le_sum (s:=univ) (fun x _ => h2 x)
  rw [sum_const,card_univ,smul_eq_mul] at h3
  obtain ⟨_,a,b⟩ := l o ho
  have h4 (x : O) : C.incoming x ≤ 2 := by
    have h := sum_le_sum (s:=univ.erase x) (fun y _ => h2 y)
    rw [sum_const,card_erase_of_mem (mem_univ x),card_univ,smul_eq_mul] at h
    rw [← add_sum_erase univ _ (mem_univ x)] at hw
    omega
  obtain ⟨j,hj⟩ : ∃ j, C.forward.signal univ v j = 0 := by
    by_contra! ne
    have heq : nnz (C.forward.signal univ v) = Fintype.card I := by simp [nnz,nz,ne]
    omega
  have hg (x : O) {i : I} (ne : i ≠ j) : C.direct x i = 0 := by
    have hd : C.direct x j ≠ 0 := by
      simpa only [he,hj,mul_zero,add_zero] using hf x j
    have h := (l x (h4 x)).2.1
    have hle := h4 x
    by_contra n
    have htwo : 1 < (nz (C.direct x)).card :=
      one_lt_card.mpr ⟨i,(mem_nz ..).mpr n,j,(mem_nz ..).mpr hd,ne⟩
    unfold nnz at h
    omega
  have : Nontrivial O := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p,hp⟩ := exists_ne o
  have ne := (l o ho).1
  have h5 := hs p o hp (C.sink p v / C.sink o v)
  have sub : nz (fun i => C.transfer univ p i -
      C.sink p v / C.sink o v * C.transfer univ o i) ⊆ {j} := by
    intro i hi
    rw [mem_singleton]
    by_contra n
    apply (mem_nz ..).mp hi
    rw [eq p i (hg p n),eq o i (hg o n),← mul_assoc,div_mul_cancel₀ _ ne,sub_self]
  have hu := h5.trans (card_le_card sub)
  rw [card_singleton] at hu
  omega

theorem triple_lower (hn : 3 ≤ Fintype.card I) (hN : Fintype.card I = Fintype.card O)
    (hf : ∀ o i, C.transfer univ o i ≠ 0) (hs : RowDistance (C.transfer univ) 2)
    (hr : (C.transfer univ).rank = Fintype.card I) :
    3 * Fintype.card I ≤ C.wires univ := by
  classical
  have : Nonempty O := Fintype.card_pos_iff.mp (by omega)
  have hrow (o) : Fintype.card I ≤ nnz (C.transfer univ o) := by
    simp [nnz,nz,hf]
  by_cases ha : C.activeCount = 0
  · rw [C.no_active ha] at hrow
    have he := sum_le_sum (s:=univ) (fun o _ => hrow o)
    rw [sum_const,card_univ,smul_eq_mul] at he
    rw [C.wires_incoming]
    simp only [incoming,sum_add_distrib]
    have := Nat.mul_le_mul_right (Fintype.card I) (show 3 ≤ Fintype.card O by omega)
    omega
  by_cases hb : C.activeCount = 1
  · obtain ⟨v,he,hw⟩ := C.one_active hb
    exact hN.symm ▸ (C.one_active_lower hn hN hf hs he).trans hw
  have := C.support_rank (Fintype.card I) (by omega) hrow
  omega

end Net

theorem Unleveled.triple_lower (G : Unleveled K I O V) (h : G.DepthAtMost d)
    {M : Matrix O I K} (hm : G.Computes M) (hn : 3 ≤ Fintype.card I)
    (hN : Fintype.card I = Fintype.card O) (hf : ∀ o i, M o i ≠ 0) (hs : RowDistance M 2)
    (hr : M.rank = Fintype.card I) : 3 * Fintype.card I ≤ G.wires := by
  rw [← G.normalize_transfer h hm] at hs hf hr
  exact ((G.normalize h).triple_lower hn hN hf hs hr).trans (G.normalize_wires h)

end FourierEndpoint.WireNetwork
