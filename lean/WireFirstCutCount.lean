import WireFirstCompress
import WireFirstCounts
import WirePadCount

namespace FourierEndpoint.WireNetwork
open Finset
variable {K I O V : Type*} {d : ℕ}

private theorem nnz_mono_of_zero {T : Type*} [Zero K] [DecidableEq K] [Fintype T]
    (f g : T → K) (zero : ∀ x, g x = 0 → f x = 0) : nnz f ≤ nnz g := by
  apply card_le_card
  intro x hx
  rw [mem_nz] at hx ⊢
  exact fun h => hx (zero x h)

namespace Net
variable [CommRing K] (G : Net K I O V d)

theorem requireThrough_direct (j : ℕ) (o : O) (i : I) :
    (G.requireThrough j).direct o i = if j=0 then G.direct o i else 0 := by
  cases j <;> simp [requireThrough,cut]

variable [DecidableEq K] [Fintype I] [Fintype O]

theorem requireThrough_wires_le (j : ℕ) (U W : Finset V) (sub : W ⊆ U) :
    (G.requireThrough j).wires W ≤ G.wires U := by
  have ext (v : V) :
    nnz ((G.requireThrough j).forward.external v) ≤ nnz (G.forward.external v) := by
    apply nnz_mono_of_zero
    intro i hi
    simp [G.requireThrough_external,hi]
  have par (v : V) :
    ((G.requireThrough j).forward.parents W v).card ≤ (G.forward.parents U v).card := by
    apply card_le_card
    intro u hu
    obtain ⟨hm,hn⟩ := mem_filter.mp hu
    apply mem_filter.mpr
    refine ⟨sub hm,?_⟩
    intro hz
    exact hn (by simp [G.requireThrough_edge,hz])
  have sink (v : V) :
    nnz ((G.requireThrough j).backward.external v) ≤ nnz (G.backward.external v) := by
    apply nnz_mono_of_zero
    intro o hz
    change (G.requireThrough j).sink o v = 0
    change G.sink o v = 0 at hz
    simp [G.requireThrough_sink,hz]
  have di (o : O) :
    nnz ((G.requireThrough j).direct o) ≤ nnz (G.direct o) := by
    apply nnz_mono_of_zero
    intro i hi
    simp [G.requireThrough_direct,hi]
  unfold wires bypass inside
  apply Nat.add_le_add
  · exact sum_le_sum (fun o _ => di o)
  calc
    _ ≤ ∑ v ∈ W, (G.forward.degree U v + nnz (G.backward.external v)) := by
      apply sum_le_sum
      intro v _
      unfold Side.degree
      exact Nat.add_le_add (Nat.add_le_add (ext v) (par v)) (sink v)
    _ ≤ _ := sum_le_sum_of_subset sub

theorem compressed_first_wires_le (j : ℕ) (hj : j+1 < d) (U : Finset V) :
    ((G.requireThrough j).compress (j+1) (by omega) hj).wires
      (U.subtype fun v => (G.requireThrough j).forward.level v ≠ j+1) ≤ G.wires U := by
  rw [(G.requireThrough j).compress_wires]
  exact G.requireThrough_wires_le j U _ (filter_subset _ _)

variable [DecidableEq I] [DecidableEq O] [DecidableEq V] [Fintype V]

def markedEdges (U : Finset V) (j : ℕ) : Finset (PadEdge I O V) :=
  univ.filter fun e => G.padWeight U e ≠ 0 ∧
    G.padStart e.1 = j ∧ j+1 < G.padEnd e.2

omit [DecidableEq I] [DecidableEq O] in
theorem markedEdges_card (U : Finset V) (j : ℕ) (hj : j+1 < d) :
    (G.markedEdges U j).card = G.kAt U j := by
  unfold markedEdges
  rw [card_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_add_distrib,
    padStart,padEnd,padWeight]
  have hext :
      (∑ i : I, ∑ v : V, if (if v ∈ U then G.forward.external v i else 0) ≠ 0 ∧
          0=j ∧ j+1 < G.forward.level v then 1 else 0) =
      if j=0 then ∑ v ∈ U, if G.forward.level v=1 then 0 else nnz (G.forward.external v) else 0 := by
    by_cases hz : j=0
    · subst j
      rw [ite_eq_left rfl,sum_comm]
      calc
        _ = ∑ v : V, if v∈U then (if G.forward.level v=1 then 0 else nnz (G.forward.external v)) else 0 := by
          apply sum_congr rfl
          intro v _
          by_cases hm : v∈U
          · by_cases hl : G.forward.level v=1
            · simp [hm,hl]
            · have ht : 1 < G.forward.level v := by have := G.forward.pos v; omega
              simp [hm,hl,ht,nnz,nz,card_filter]
          · simp [hm]
        _ = _ := by rw [sum_ite_mem,univ_inter]
    · simp [hz,Ne.symm hz]
  have hdir :
      (∑ i : I, ∑ o : O, if G.direct o i ≠ 0 ∧ 0=j ∧ j+1 < d then 1 else 0) =
      if j=0 then G.bypass else 0 := by
    by_cases hz : j=0
    · subst j
      rw [ite_eq_left rfl,sum_comm]
      simp [hj,bypass,nnz,nz,card_filter]
    · simp [hz,Ne.symm hz]
  have hint :
      (∑ u : V, ∑ v : V, if
          (if u ∈ U ∧ v ∈ U then G.forward.edge v u else 0) ≠ 0 ∧
            G.forward.level u = j ∧ j+1 < G.forward.level v then 1 else 0) =
      ∑ u ∈ U, if G.forward.level u=j then
        (U.filter fun v => G.backward.edge u v ≠ 0 ∧
          G.backward.level v+1 ≠ G.backward.level u).card else 0 := by
    calc
      _ = ∑ u : V, if u∈U then (if G.forward.level u=j then
          (U.filter fun v => G.backward.edge u v ≠ 0 ∧
            G.backward.level v+1 ≠ G.backward.level u).card else 0) else 0 := by
        apply sum_congr rfl
        intro u _
        by_cases hu : u∈U
        · by_cases hl : G.forward.level u=j
          · rw [ite_eq_left hu,ite_eq_left hl,card_filter,← univ_inter U,
              ← sum_ite_mem]
            apply sum_congr rfl
            intro v _
            by_cases hv : v∈U
            · by_cases he : G.forward.edge v u = 0
              · simp [hu,hv,he,backward]
              · have er := G.forward.earlier v u he
                have bu := G.below u
                have bv := G.below v
                have eq : j+1 < G.forward.level v ↔
                    d-G.forward.level v+1 ≠ d-G.forward.level u := by omega
                simp [hu,hv,hl,he,backward,eq]
            · simp [hu,hv]
          · simp [hu,hl]
        · simp [hu]
      _ = _ := by rw [sum_ite_mem,univ_inter]
  have hsink :
      (∑ v : V, ∑ o : O, if (if v ∈ U then G.sink o v else 0) ≠ 0 ∧
          G.forward.level v=j ∧ j+1<d then 1 else 0) =
      ∑ v ∈ U, if G.forward.level v=j then
        (if G.backward.level v=1 then 0 else nnz (G.backward.external v)) else 0 := by
    calc
      _ = ∑ v : V, if v∈U then (if G.forward.level v=j then
          (if G.backward.level v=1 then 0 else nnz (G.backward.external v)) else 0) else 0 := by
        apply sum_congr rfl
        intro v _
        by_cases hv : v∈U
        · by_cases hl : G.forward.level v=j
          · have hb : d-j ≠ 1 := by omega
            simp only [hv,hl,hj,hb,nnz,nz,backward,
              ite_true,ite_false,and_true]
            exact (Finset.card_filter (fun o : O => G.sink o v ≠ 0) univ).symm

          · simp [hv,hl]
        · simp [hv]
      _ = _ := by rw [sum_ite_mem,univ_inter]
  refine Eq.trans (congrArg₂ Nat.add (congrArg₂ Nat.add hext hint) (congrArg₂ Nat.add hdir hsink)) ?_
  rw [kAt]
  by_cases hz : j=0
  · subst j
    simp only [ite_true]
    have hzero : ∀ v : V, G.forward.level v ≠ 0 := fun v => Nat.ne_of_gt (G.forward.pos v)
    simp [hzero,add_comm]
  · simp only [hz,ite_false]
    let f (u : V) : ℕ := if G.forward.level u = j then
      (U.filter fun v => G.backward.edge u v ≠ 0 ∧
        G.backward.level v+1 ≠ G.backward.level u).card else 0
    let g (u : V) : ℕ := if G.forward.level u = j then
      (if G.backward.level u=1 then 0 else nnz (G.backward.external u)) else 0
    change (0 + ∑ u ∈ U, f u) + (0 + ∑ u ∈ U, g u) = _
    refine Eq.trans (congrArg₂ Nat.add (Nat.zero_add _) (Nat.zero_add _)) ?_
    refine Eq.trans (Finset.sum_add_distrib (s:=U) (f:=f) (g:=g)).symm ?_
    apply sum_congr rfl
    intro v _
    rw [Side.skipDegree_eq]
    simp only [f,g]
    split <;> simp [add_comm]

omit [DecidableEq I] [DecidableEq O] in
/-- Each edge crossing the compressed missing-level cut injects into the
original nonadjacent edges whose source level is j. -/
theorem compressed_first_cutCount_le (j : ℕ) (hj : j+1 < d) (U : Finset V) :
    ((G.requireThrough j).compress (j+1) (by omega) hj).cutCount
        (U.subtype fun v => (G.requireThrough j).forward.level v ≠ j+1) j ≤
      G.kAt U j := by
  classical
  let A := G.requireThrough j
  let C := A.compress (j+1) (by omega) hj
  let S := U.subtype (fun v => A.forward.level v ≠ j+1)
  change C.cutCount S j ≤ G.kAt U j
  rw [← G.markedEdges_card U j hj,cutCount]
  let lift : PadEdge I O (A.Omit (j+1)) → PadEdge I O V :=
    Prod.map (Sum.map id Subtype.val) (Sum.map Subtype.val id)
  have injective_lift : Function.Injective lift :=
    (Function.injective_id.sumMap Subtype.val_injective).prodMap
      (Subtype.val_injective.sumMap Function.injective_id)
  apply card_le_card_of_injOn lift _ injective_lift.injOn
  intro e he
  have hm := (mem_filter.mp he).2
  obtain ⟨hw,hs,ht⟩ := hm
  have low (u : A.Omit (j+1)) (hh : C.forward.level u ≤ j) :
      G.forward.level u.val < j+1 := by
    have ne := u.property
    change (A.forward.level u.val ≠ j+1) at ne
    dsimp [A] at ne
    rw [requireThrough_level] at ne
    change (if A.forward.level u.val < j+1 then A.forward.level u.val else
      A.forward.level u.val-1) ≤ j at hh
    dsimp [A] at hh
    simp only [requireThrough_level] at hh
    split_ifs at hh <;> omega
  have high (v : A.Omit (j+1)) (hh : j < C.forward.level v) :
      j+1 < G.forward.level v.val := by
    have ne := v.property
    change A.forward.level v.val ≠ j+1 at ne
    dsimp [A] at ne
    rw [requireThrough_level] at ne
    change j < (if A.forward.level v.val < j+1 then A.forward.level v.val else
      A.forward.level v.val-1) at hh
    dsimp [A] at hh
    simp only [requireThrough_level] at hh
    split_ifs at hh <;> omega
  rcases e with ⟨s,t⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  cases s with
  | inl i =>
    cases t with
    | inl v =>
      have hv := high v ht
      change (if v∈S then A.forward.external v.val i else 0) ≠ 0 at hw
      have hmem : v ∈ S := by by_contra hn; simp [hn] at hw
      have hmU : v.val ∈ U := mem_subtype.mp hmem
      simp only [hmem,ite_true] at hw
      change (G.requireThrough j).forward.external v.val i ≠ 0 at hw
      rw [G.first_crossing_external j _ _ hv] at hw
      have h0 : j=0 := by by_contra hn; simp [hn] at hw
      simp only [h0,ite_true] at hw
      change (if v.val∈U then G.forward.external v.val i else 0) ≠ 0 ∧
        0=j ∧ j+1<G.forward.level v.val
      exact ⟨by simpa [hmU] using hw,h0.symm,hv⟩
    | inr o =>
      change (G.requireThrough j).direct o i ≠ 0 at hw
      rw [G.requireThrough_direct] at hw
      have h0 : j=0 := by by_contra hn; simp [hn] at hw
      simp only [h0,ite_true] at hw
      change G.direct o i ≠ 0 ∧ 0=j ∧ j+1<d
      exact ⟨hw,h0.symm,hj⟩
  | inr u =>
    have hu := low u hs
    cases t with
    | inl v =>
      have hv := high v ht
      change (if u∈S ∧ v∈S then A.forward.edge v.val u.val else 0) ≠ 0 at hw
      have hmUV : u∈S ∧ v∈S := by by_contra hn; simp [hn] at hw
      have hmU : u.val∈U ∧ v.val∈U := ⟨mem_subtype.mp hmUV.1,mem_subtype.mp hmUV.2⟩
      simp only [hmUV] at hw
      change (G.requireThrough j).forward.edge v.val u.val ≠ 0 at hw
      rw [G.first_crossing_edge j _ _ hu hv] at hw
      have h0 : G.forward.level u.val=j := by by_contra hn; simp [hn] at hw
      simp only [h0,ite_true] at hw
      change (if u.val∈U ∧ v.val∈U then G.forward.edge v.val u.val else 0) ≠ 0 ∧
        G.forward.level u.val=j ∧ j+1<G.forward.level v.val
      exact ⟨by simpa [hmU] using hw,h0,hv⟩
    | inr o =>
      change (if u∈S then A.sink o u.val else 0) ≠ 0 at hw
      have hmU : u∈S := by by_contra hn; simp [hn] at hw
      have hm' : u.val∈U := mem_subtype.mp hmU
      simp only [hmU,ite_true] at hw
      change (G.requireThrough j).sink o u.val ≠ 0 at hw
      rw [G.first_crossing_sink j _ _ hu] at hw
      have h0 : G.forward.level u.val=j := by by_contra hn; simp [hn] at hw
      simp only [h0,ite_true] at hw
      change (if u.val∈U then G.sink o u.val else 0) ≠ 0 ∧
        G.forward.level u.val=j ∧ j+1<d
      exact ⟨by simpa [hm'] using hw,h0,hj⟩

end Net
end FourierEndpoint.WireNetwork
