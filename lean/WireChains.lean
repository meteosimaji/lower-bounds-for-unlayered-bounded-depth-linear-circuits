import WireSharp

open Finset

namespace FourierEndpoint.WireNetwork.Chains

variable {r d : ℕ} {I O : Type}

abbrev Vertex (r : ℕ) (ρ : Fin (d-1) → ℕ) :=
  {v : Fin r × Fin (d-1) // ρ v.2 ≤ v.1.val}

variable (ρ : Fin (d-1) → ℕ)

def level (v : Vertex r ρ) : ℕ := v.val.2.val + 1

theorem below (v : Vertex r ρ) : level ρ v < d := by
  unfold level
  have := v.val.2.isLt
  omega

def visits (j : Fin r) (u : ℕ) : Prop :=
  u = d ∨ ∃ h : Fin (d-1), u = h.val + 1 ∧ ρ h ≤ j.val

noncomputable def successor (j : Fin r) (t : ℕ) : ℕ :=
  sInf {u : ℕ | t < u ∧ visits ρ j u}

theorem successor_spec (j : Fin r) {t : ℕ} (ht : t < d) :
    t < successor ρ j t ∧ visits ρ j (successor ρ j t) :=
  Nat.sInf_mem (s:={u | t < u ∧ visits ρ j u}) ⟨d,ht,.inl rfl⟩

theorem successor_le (j : Fin r) {t u : ℕ} (ht : t < u) (hu : visits ρ j u) :
    successor ρ j t ≤ u :=
  Nat.sInf_le (s:={z | t < z ∧ visits ρ j z}) ⟨ht,hu⟩

theorem successor_skip (j : Fin r) {t : ℕ} (h : Fin (d-1)) (lo : t < h.val + 1)
    (hi : h.val + 1 < successor ρ j t) :
    j.val < ρ h ∧ successor ρ j t = successor ρ j (h.val + 1) := by
  have hn : h.val + 1 < d := by omega
  have hs := successor_spec ρ j hn
  exact ⟨lt_of_not_ge fun he => hi.not_ge (successor_le ρ j lo (.inr ⟨h,rfl,he⟩)),
    le_antisymm (successor_le ρ j (lo.trans hs.1) hs.2)
      (successor_le ρ j hi (successor_spec ρ j (lo.trans hn)).2)⟩

variable (a : Fin r ↪ O)

noncomputable def dest (j : Fin r) (t : ℕ) : O ⊕ Vertex r ρ :=
  if he : ∃ h : Fin (d-1), successor ρ j t = h.val+1 ∧ ρ h ≤ j.val
  then .inr ⟨(j,he.choose),he.choose_spec.2⟩ else .inl (a j)

theorem dest_step (j : Fin r) {t : ℕ} {v : Vertex r ρ}
    (he : dest ρ a j t = .inr v) :
    v.val.1 = j ∧ successor ρ j t = level ρ v := by
  unfold dest at he
  split at he
  · rename_i h
    cases he
    exact ⟨rfl,h.choose_spec.1⟩
  · contradiction

theorem dest_last (j : Fin r) {t : ℕ} {o : O} (ht : t < d)
    (he : dest ρ a j t = .inl o) :
    o = a j ∧ successor ρ j t = d := by
  unfold dest at he
  split at he
  · contradiction
  · rename_i h
    cases he
    exact ⟨rfl,(successor_spec ρ j ht).2.resolve_right h⟩

theorem dest_congr (j : Fin r) {t u : ℕ} (h : successor ρ j t = successor ρ j u) :
    dest ρ a j t = dest ρ a j u := by
  unfold dest
  simp only [h]

open scoped Classical

variable (K : Type) [Field K] (b : Fin r ↪ I)

noncomputable def input (q : O ⊕ Vertex r ρ) (i : I) : K :=
  if ∃ j, b j = i ∧ dest ρ a j 0 = q then 1 else 0

noncomputable def link (q : O ⊕ Vertex r ρ) (v : Vertex r ρ) : K :=
  if dest ρ a v.val.1 (level ρ v) = q then 1 else 0

theorem input_ne {q : O ⊕ Vertex r ρ} {i : I} (h : input ρ a K b q i ≠ 0) :
    ∃ j, b j = i ∧ dest ρ a j 0 = q := by
  simpa only [input,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] using h

theorem link_ne {q : O ⊕ Vertex r ρ} {v : Vertex r ρ} (h : link ρ a K q v ≠ 0) :
    dest ρ a v.val.1 (level ρ v) = q := by
  simpa only [link,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] using h

noncomputable def circuit (hd : 0 < d) : Net K I O (Vertex r ρ) d where
  depth := hd
  forward := {
    level := level ρ
    pos _ := Nat.succ_pos _
    external v := input ρ a K b (.inr v)
    edge v := link ρ a K (.inr v)
    earlier _ u he := (successor_spec ρ u.val.1 (below ρ u)).1.trans_eq
      (dest_step ρ a _ (link_ne ρ a K he)).2
  }
  below := below ρ
  sink o := link ρ a K (.inl o)
  direct o := input ρ a K b (.inl o)

theorem tagIndex_eq (hd : 0 < d) (v : Vertex r ρ) :
    (circuit ρ a K b hd).tagIndex v = v.val.2 := rfl

theorem dest_value (j : Fin r) {t : ℕ} (ht : t < d) (o : O) :
    Sum.elim (fun p => if p = o then (1:K) else 0)
      (fun v : Vertex r ρ => if a v.val.1 = o then 1 else 0)
      (dest ρ a j t) =
        (if a j = o then 1 else 0) := by
  cases he : dest ρ a j t with
  | inl p => simp [(dest_last ρ a j ht he).1]
  | inr v => simp [(dest_step ρ a j he).1]


variable (hd : 0 < d)

theorem backward_signal :
    (circuit ρ a K b hd).backward.signal univ =
      (fun v o => if a v.val.1 = o then 1 else 0) := by
  symm
  apply Side.signal_unique
  intro v o
  cases he : dest ρ a v.val.1 (level ρ v) with
  | inl p =>
    have hp := (dest_last ρ a _ (below ρ v) he).1
    simp [circuit, Net.backward, link, he, hp]
  | inr w =>
    have hw := (dest_step ρ a _ he).1
    rw [sum_eq_single w]
    · simp [circuit,Net.backward,link,he,hw]
    · intro u _ hu
      simp [circuit,Net.backward,link,he,Ne.symm hu]
    · simp

theorem transfer :
    (circuit ρ a K b hd).transfer univ =
      Matrix.of fun o i => if ∃ j, a j = o ∧ b j = i then 1 else 0 := by
  ext o i
  rw [Net.transfer_eq_backward,backward_signal]
  by_cases hi : ∃ j, b j = i
  · obtain ⟨j,rfl⟩ := hi
    cases he : dest ρ a j 0 with
    | inl p =>
      have hp := (dest_last ρ a _ hd he).1
      simp [circuit,input,b.injective.eq_iff,he,hp]
    | inr w =>
      have hw := (dest_step ρ a _ he).1
      simp [circuit,input,b.injective.eq_iff,he,mul_ite,hw]
  · push Not at hi
    simp [circuit,input,hi]

variable [DecidableEq K] [Fintype I] [Fintype O]

omit [Fintype I] in
theorem degree (v : Vertex r ρ) :
    (circuit ρ a K b hd).backward.degree univ v = 1 := by
  have h : ∑ q, (if link ρ a K q v ≠ 0 then 1 else 0 : ℕ) = 1 := by
    simp [link]
  rw [Fintype.sum_sum_type] at h
  rw [Side.degree,nnz,nz,Side.parents,card_filter,card_filter]
  exact h

theorem source :
    (circuit ρ a K b hd).sourceWires univ = r := by
  have h : ∑ q, nnz (input ρ a K b q) = r := by
    simp only [nnz,nz,card_filter]
    rw [sum_comm]
    have he : (∑ _ : Fin r, 1) =
        ∑ i, ∑ q, (if input ρ a K b q i ≠ 0 then 1 else 0 : ℕ) := by
      apply Fintype.sum_of_injective b b.injective
      · intro i hi
        change ¬ (∃ j, b j = i) at hi
        push Not at hi
        simp [input,hi]
      · intro j
        simp [input,b.injective.eq_iff]
    rw [← he]
    simp
  rw [Fintype.sum_sum_type] at h
  exact h

omit [Fintype I] in
theorem out (h : Fin (d-1)) :
    (circuit ρ a K b hd).outWires univ h = r - ρ h := by
  have eq : (univ.filter fun v : Vertex r ρ => v.val.2 = h).card =
      (univ.filter fun j : Fin r => ¬ j.val < ρ h).card := by
    apply card_bij fun v _ => v.val.1
    · intro v hv
      apply mem_filter.mpr
      have hve := (mem_filter.mp hv).2
      exact ⟨mem_univ _,not_lt.mpr (hve ▸ v.property)⟩
    · intro v hv w hw hj
      exact Subtype.ext (Prod.ext hj ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm))
    · intro j hj
      exact ⟨⟨(j,h),le_of_not_gt (mem_filter.mp hj).2⟩, mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  simp only [Net.outWires,tagIndex_eq,degree,sum_const,smul_eq_mul,mul_one]
  refine eq.trans ?_
  have hc := card_filter_add_card_filter_not (s:=univ) (fun j : Fin r => j.val < ρ h)
  rw [Fin.card_filter_val_lt,card_univ,Fintype.card_fin] at hc
  omega

theorem wire_count (hr : ∀ h, ρ h ≤ r) :
    (circuit ρ a K b hd).wires univ + ∑ h, ρ h = d*r := by
  rw [← Net.wire_budget,source,add_assoc,← sum_add_distrib]
  simp only [out, Nat.sub_add_cancel (hr _),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Nat.sub_mul,one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left r hd)]

end FourierEndpoint.WireNetwork.Chains
