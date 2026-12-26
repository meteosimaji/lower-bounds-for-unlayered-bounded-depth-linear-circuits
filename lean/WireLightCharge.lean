import WireSignalNeighbor

open Finset

namespace FourierEndpoint.WireNetwork.Net

open scoped Classical

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    [Fintype O] {d : ℕ} (C : Net K I O V d)

noncomputable def nearSignals (T : Finset V) (r : ℕ) (o : O) : Finset V :=
  T.filter fun v => Approximates (C.transfer univ o) (C.forward.signal univ v) r

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem mem_nearSignals (T : Finset V) (r : ℕ) (o : O) (v : V) :
    v ∈ C.nearSignals T r o ↔ v ∈ T ∧
      Approximates (C.transfer univ o) (C.forward.signal univ v) r :=
  mem_filter

omit [Fintype O] in
theorem near_count (S : Finset O) (T : Finset V) {r s : ℕ} (hr : r+r < s)
    (hs : RowDistance (C.transfer univ) s) :
    ∑ o ∈ S, (C.nearSignals T r o).card ≤ T.card := by
  simp only [nearSignals,card_filter]
  rw [sum_comm,show T.card = ∑ _v ∈ T, 1 by simp]
  refine sum_le_sum fun v _ => ?_
  rw [← card_filter]
  apply card_le_one.mpr
  exact fun _ hx _ hy => Approximates.unique hr hs (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem light_charge (hn : 4 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    {o : O} (ho : o ∈ C.lightOutputs) :
    2 ≤ (C.nearSignals (C.forward.generators (Fintype.card I - 2)) 2 o).card +
      (C.nearSignals (C.forward.extra (Fintype.card I - 2)) 2 o).card := by
  let n := Fintype.card I
  obtain ⟨u,c,hc,h⟩ := C.generator_of_light (by omega) hf ⟨o,ho⟩
  have hx : Approximates (C.transfer univ o) (C.forward.signal univ u.val) 1 :=
    ⟨c,hc,nz (C.direct o),(mem_filter.mp ho).2.2,
      fun i hi => h i (not_not.mp (mt (mem_nz ..).mpr hi))⟩
  obtain ⟨ha,hb⟩ := (mem_filter.mp u.property).2
  have hg : u.val ∈ C.forward.generators (n-2) :=
    mem_filter.mpr ⟨mem_univ _,(show n-2 ≤ Fintype.card I-1 by unfold n; omega).trans ha,hb⟩
  have hu : u.val ∈ C.nearSignals (C.forward.generators (n-2)) 2 o :=
    (C.mem_nearSignals ..).mpr ⟨hg,hx.mono (by decide)⟩
  by_cases hp : 2 ≤ C.forward.overhead u.val
  · have hu' : u.val ∈ C.nearSignals (C.forward.extra (n-2)) 2 o :=
      (C.mem_nearSignals ..).mpr ⟨mem_filter.mpr ⟨hg,hp⟩,hx.mono (by decide)⟩
    exact Nat.add_le_add (card_pos.mpr ⟨_,hu⟩) (card_pos.mpr ⟨_,hu'⟩)
  obtain ⟨v,hv,hne,b,hb,ha,f⟩ := C.forward.cheap_parent
    (show 2 ≤ n-2 by unfold n; omega) (u := u.val) (by unfold n; omega) hb (lt_of_not_ge hp)
  have hv' : v ∈ C.nearSignals (C.forward.generators (n-2)) 2 o := by
    rw [C.mem_nearSignals]
    refine ⟨hv,c*b,mul_ne_zero hc hb,nz (C.direct o) ∪ nz (C.forward.external u.val),?_,?_⟩
    · exact (card_union_le _ _).trans (Nat.add_le_add (mem_filter.mp ho).2.2 ha.le)
    intro i hi
    rw [mem_union,not_or] at hi
    have he := h i (not_not.mp (mt (mem_nz ..).mpr hi.1))
    exact he.trans (by rw [f i (not_not.mp (mt (mem_nz ..).mpr hi.2)), mul_assoc])
  exact Nat.le_add_right_of_le (one_lt_card.mpr ⟨v,hv',u.val,hu,hne⟩)

theorem twice_light (hn : 4 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 5) :
    2 * C.lightOutputs.card ≤ (C.forward.generators (Fintype.card I - 2)).card +
      (C.forward.extra (Fintype.card I - 2)).card := by
  have h := sum_le_sum (s := C.lightOutputs) fun _ ho => C.light_charge hn hf ho
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib] at h
  exact h.trans (Nat.add_le_add (C.near_count _ _ (by decide : 2+2 < 5) hs)
    (C.near_count _ _ (by decide : 2+2 < 5) hs))

end FourierEndpoint.WireNetwork.Net
