import WirePadTrace
namespace FourierEndpoint.WireNetwork
open Finset
variable {K I O V : Type*} {d : ℕ}
namespace Net
variable [CommRing K] [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V]
  [Fintype I] [Fintype O] [Fintype V] (G : Net K I O V d)

def cutCount (U : Finset V) (j : ℕ) : ℕ :=
  (univ.filter fun e : PadEdge I O V => G.padWeight U e ≠ 0 ∧
    G.padStart e.1 ≤ j ∧ j < G.padEnd e.2).card


omit [DecidableEq I] [DecidableEq O] in
theorem labelCount_eq (U : Finset V) :
    (univ.filter fun e : PadEdge I O V => G.padWeight U e ≠ 0).card = G.wires U := by
  rw [card_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, padWeight]
  simp only [wires, bypass, inside, Side.degree, Side.parents, nnz, nz, backward,
    sum_add_distrib, card_filter]
  have hext : (∑ i : I, ∑ v : V, if (if v ∈ U then G.forward.external v i else 0) ≠ 0 then 1 else 0) =
      ∑ v ∈ U, ∑ i : I, if G.forward.external v i ≠ 0 then 1 else 0 := by
    rw [sum_comm]
    rw [← sum_filter_of_ne (p := fun v => v ∈ U) (by
      intro v _ hv
      by_contra h
      simp [h] at hv)]
    simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro v hv
    simp [hv]
  have hint : (∑ u : V, ∑ v : V, if (if u ∈ U ∧ v ∈ U then G.forward.edge v u else 0) ≠ 0 then 1 else 0) =
      ∑ v ∈ U, ∑ u ∈ U, if G.forward.edge v u ≠ 0 then 1 else 0 := by
    rw [sum_comm]
    rw [← sum_filter_of_ne (p := fun v => v ∈ U) (by
      intro v _ hv
      by_contra h
      simp [h] at hv)]
    simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro v hv
    simp only [hv, and_true]
    rw [← sum_filter_of_ne (p := fun u => u ∈ U) (by
      intro u _ hu
      by_contra h
      simp [h] at hu)]
    simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro u hu
    simp [hu]
  have hsink : (∑ u : V, ∑ o : O, if (if u ∈ U then G.sink o u else 0) ≠ 0 then 1 else 0) =
      ∑ u ∈ U, (univ.filter fun o => G.sink o u ≠ 0).card := by
    rw [← sum_filter_of_ne (p := fun v => v ∈ U) (by
      intro v _ hv
      by_contra h
      simp [h] at hv)]
    simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro u hu
    rw [card_filter]
    simp [hu]
  erw [hext, hint, hsink]
  erw [sum_comm (f := fun i o => if G.direct o i ≠ 0 then (1 : ℕ) else 0)]
  ac_rfl

omit [DecidableEq I] [DecidableEq O] in
theorem cutCount_le_wires (U : Finset V) (j : ℕ) : G.cutCount U j ≤ G.wires U := by
  rw [← G.labelCount_eq U]
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V] [Fintype I] [Fintype O] [Fintype V] in
theorem padAt_bounds {e : PadEdge I O V} {k : ℕ} {p : PadPoint I O V d}
    (h : G.padStart e.1 < G.padEnd e.2) (hp : G.padAt e k p) :
    G.padStart e.1 ≤ k ∧ k ≤ G.padEnd e.2 := by
  rcases hp with ⟨hs,_⟩ | ⟨ht,_⟩ | ⟨r,_,_,ha,hb,_⟩ <;> omega

omit [Fintype I] [Fintype O] [Fintype V] in
theorem padEdge_trace (U : Finset V) (v u : PadVertex I O V d)
    (h : (G.pad U).forward.edge v u ≠ 0) :
    ∃ e : PadEdge I O V, G.padWeight U e ≠ 0 ∧
      G.padAt e (G.padLevel u) (padVertexPoint u) ∧
      G.padAt e (G.padLevel v) (padVertexPoint v) := by
  have hl := (G.pad_first U).step v u h
  change G.padLevel u + 1 = G.padLevel v at hl
  change (if G.padLevel u + 1 = G.padLevel v then G.padEdgeRaw U v u else 0) ≠ 0 at h
  rw [ite_eq_left hl] at h
  cases v with
  | inl v =>
    cases u with
    | inl u =>
      exact ⟨(.inr u,.inl v),h,G.padAt_start _,G.padAt_end _⟩
    | inr r =>
      have hr : G.padLive U r ∧ r.1.2 = .inl v := by
        by_contra hn
        simp [padEdgeRaw,hn] at h
      refine ⟨r.1,hr.1.1,G.padAt_relay U r hr.1,Or.inr (Or.inl ⟨?_,?_⟩)⟩
      · rw [hr.2]; rfl
      · simp [padVertexPoint,padTargetPoint,hr.2]
  | inr r =>
    cases u with
    | inl u =>
      have hr : G.padLive U r ∧ r.1.1 = .inr u := by
        by_contra hn
        simp [padEdgeRaw,hn] at h
      refine ⟨r.1,hr.1.1,Or.inl ⟨?_,?_⟩,G.padAt_relay U r hr.1⟩
      · rw [hr.2]; rfl
      · simp [padVertexPoint,padSourcePoint,hr.2]
    | inr s =>
      have hr : G.padLive U r ∧ G.padLive U s ∧ r.1 = s.1 := by
        by_contra hn
        simp [padEdgeRaw,hn] at h
      refine ⟨r.1,hr.1.1,?_,G.padAt_relay U r hr.1⟩
      rw [hr.2.2]
      exact G.padAt_relay U s hr.2.1

omit [DecidableEq I] [DecidableEq O] [DecidableEq V] [Fintype I] [Fintype O] [Fintype V] in
theorem padVertexPoint_injective :
    Function.Injective (padVertexPoint (I := I) (O := O) (V := V) (d := d)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [padVertexPoint]


theorem pad_cut_trace (U : Finset V) (j : ℕ) (hd : 2 ≤ d)
    (e' : PadEdge I O (PadVertex I O V d))
    (h : (G.pad U).padWeight univ e' ≠ 0)
    (ha : (G.pad U).padStart e'.1 ≤ j)
    (hb : j < (G.pad U).padEnd e'.2) :
    ∃ e : PadEdge I O V, G.padWeight U e ≠ 0 ∧
      G.padAt e j (match e'.1 with | .inl i => .source i | .inr v => padVertexPoint v) ∧
      G.padAt e (j+1) (match e'.2 with | .inl v => padVertexPoint v | .inr o => .output o) := by
  rcases e' with ⟨s,t⟩
  cases s with
  | inl i =>
    cases t with
    | inl v =>
      have hn : (G.pad U).forward.external v i ≠ 0 := by simpa [padWeight] using h
      have hv := (G.pad_first U).source v i hn
      change j < G.padLevel v at hb
      change G.padLevel v = 1 at hv
      have hj : j = 0 := by omega
      subst j
      exact G.padExternal_trace U v i hn
    | inr o => simp [padWeight,pad] at h
  | inr u =>
    cases t with
    | inl v =>
      have hn : (G.pad U).forward.edge v u ≠ 0 := by simpa [padWeight] using h
      have hh := (G.pad_first U).step v u hn
      change G.padLevel u + 1 = G.padLevel v at hh
      change G.padLevel u ≤ j at ha
      change j < G.padLevel v at hb
      have hj : j = G.padLevel u := by omega
      subst j
      rw [hh]
      exact G.padEdge_trace U v u hn
    | inr o =>
      have hn : (G.pad U).sink o u ≠ 0 := by simpa [padWeight] using h
      have hh : G.padLevel u + 1 = d := by
        by_contra hn'
        simp [pad,hn'] at hn
      change G.padLevel u ≤ j at ha
      change j < d at hb
      have hj : j = d-1 := by omega
      subst j
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      exact G.padSink_trace U o u hn

set_option maxHeartbeats 1000000 in
theorem pad_cut_le_cutCount (U : Finset V) (j : ℕ) (hd : 2 ≤ d) :
    (G.pad U).cutCount univ j ≤ G.cutCount U j := by
  classical
  let s : Finset (PadEdge I O (PadVertex I O V d)) :=
    univ.filter fun e => (G.pad U).padWeight univ e ≠ 0 ∧
      (G.pad U).padStart e.1 ≤ j ∧ j < (G.pad U).padEnd e.2
  let t : Finset (PadEdge I O V) := univ.filter fun e => G.padWeight U e ≠ 0 ∧
    G.padStart e.1 ≤ j ∧ j < G.padEnd e.2
  change s.card ≤ t.card
  have H : ∀ a : s, ∃ e : PadEdge I O V, G.padWeight U e ≠ 0 ∧
      G.padAt e j (match a.val.1 with | .inl i => .source i | .inr v => padVertexPoint v) ∧
      G.padAt e (j+1) (match a.val.2 with | .inl v => padVertexPoint v | .inr o => .output o) := by
    intro a
    have h := (mem_filter.mp a.property).2
    exact G.pad_cut_trace U j hd a.val h.1 h.2.1 h.2.2
  let f (a : s) : PadEdge I O V := Classical.choose (H a)
  have hf (a : s) := Classical.choose_spec (H a)
  let F (a : s) : t := ⟨f a, mem_filter.mpr ⟨mem_univ _, by
    have ha := hf a
    have hwt := G.padWeight_forward U (f a) ha.1
    have h1 := G.padAt_bounds hwt ha.2.1
    have h2 := G.padAt_bounds hwt ha.2.2
    exact ⟨ha.1,h1.1,by omega⟩⟩⟩
  apply card_le_card_of_injective (f := F)
  intro a b hab
  have hh : f a = f b := congrArg Subtype.val hab
  change Classical.choose (H a) = Classical.choose (H b) at hh
  have ha := hf a
  have hb := hf b
  rw [← hh] at hb
  have hwt := G.padWeight_forward U (f a) ha.1
  have h1 := G.padAt_unique (f a) j hwt ha.2.1 hb.2.1
  have h2 := G.padAt_unique (f a) (j+1) hwt ha.2.2 hb.2.2
  apply Subtype.ext
  apply Prod.ext
  · rcases hsa : a.val.1 with i | u <;> rcases hsb : b.val.1 with i' | u' <;>
      simp only [hsa,hsb] at h1 ⊢
    · injection h1 with hh
      rw [hh]
    · cases u' <;> simp [padVertexPoint] at h1
    · cases u <;> simp [padVertexPoint] at h1
    · exact congrArg Sum.inr (padVertexPoint_injective h1)
  · rcases hsa : a.val.2 with v | o <;> rcases hsb : b.val.2 with v' | o' <;>
      simp only [hsa,hsb] at h2 ⊢
    · exact congrArg Sum.inl (padVertexPoint_injective h2)
    · cases v <;> simp [padVertexPoint] at h2
    · cases v' <;> simp [padVertexPoint] at h2
    · injection h2 with hh
      rw [hh]

set_option linter.unusedSimpArgs false in
omit [DecidableEq I] [DecidableEq O] in
theorem layered_cut_eq_layer (H : G.Layered) (j : ℕ) :
    G.cutCount univ j = G.layer univ j := by
  unfold cutCount
  rw [card_filter]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,padWeight,mem_univ,true_and,
    ite_true,padStart,padEnd,H.nodirect,Matrix.zero_apply,ne_eq,not_true_eq_false,false_and,ite_false,
    sum_const_zero,add_zero,zero_add,sum_add_distrib]
  unfold layer port Side.degree Side.parents nnz nz
  simp only [backward,card_filter]
  -- move the three label blocks into vertex-first order
  have hext : (∑ i : I, ∑ v : V, if G.forward.external v i ≠ 0 ∧ 0 ≤ j ∧ j < G.forward.level v then 1 else 0) =
      ∑ v : V, ∑ i : I, if G.forward.level v - 1 = j then
        (if G.forward.external v i ≠ 0 then 1 else 0) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro i _
    by_cases h : G.forward.external v i = 0
    · simp [h]
    · have hv := H.first.source v i h
      simp [h,hv,eq_comm]
  have hint : (∑ u : V, ∑ v : V, if G.forward.edge v u ≠ 0 ∧ G.forward.level u ≤ j ∧ j < G.forward.level v then 1 else 0) =
      ∑ v : V, ∑ u : V, if G.forward.level v - 1 = j then
        (if G.forward.edge v u ≠ 0 then 1 else 0) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    by_cases h : G.forward.edge v u = 0
    · simp [h]
    · have hv := H.first.step v u h
      have eq : G.forward.level u ≤ j ∧ j < G.forward.level v ↔ G.forward.level v - 1 = j := by omega
      simp [h,eq]
  have hsink : (∑ u : V, ∑ o : O, if G.sink o u ≠ 0 ∧ G.forward.level u ≤ j ∧ j < d then 1 else 0) =
      ∑ u : V, ∑ o : O, if G.forward.level u = j then
        (if G.sink o u ≠ 0 then 1 else 0) else 0 := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro o _
    by_cases h : G.sink o u = 0
    · simp [h]
    · have hv := H.last.source u o h
      change d - G.forward.level u = 1 at hv
      have hb := G.below u
      have eq : G.forward.level u ≤ j ∧ j < d ↔ G.forward.level u = j := by omega
      simp [h,eq]
  erw [hext,hint,hsink]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  erw [card_filter]
  split_ifs <;> simp_all [ite_not]
  all_goals
    apply sum_congr rfl
    intro o _
    by_cases h : G.sink o v = 0 <;> simp [h]

theorem pad_layer_le_cutCount (U : Finset V) (j : ℕ) (hd : 2 ≤ d) :
    (G.pad U).layer univ j ≤ G.cutCount U j := by
  rw [← (G.pad U).layered_cut_eq_layer (G.pad_layered U)]
  exact G.pad_cut_le_cutCount U j hd


end Net
end FourierEndpoint.WireNetwork
