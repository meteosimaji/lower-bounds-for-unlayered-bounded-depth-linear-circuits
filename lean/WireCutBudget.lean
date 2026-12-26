import WirePacked

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

theorem classCut_le_original (U : Finset V) (j i : ℕ) (hj : j+1 < d) :
    G.classCut U j i ≤ G.cutCount U (if i < j then i else i+1) := by
  classical
  let A := G.requireThrough j
  let H := A.compress (j+1) (by omega) hj
  let T := U.subtype fun v => A.forward.level v ≠ j+1
  let lift : PadEdge I O (A.Omit (j+1)) → PadEdge I O V :=
    Prod.map (Sum.map id Subtype.val) (Sum.map Subtype.val id)
  have hinj : Function.Injective lift :=
    (Function.injective_id.sumMap Subtype.val_injective).prodMap
      (Subtype.val_injective.sumMap Function.injective_id)
  have hw (e : PadEdge I O (A.Omit (j+1))) :
      H.padWeight T e = (G.trim j).padWeight U (lift e) := by
    rw [G.trim_eq_requireThrough (by omega) j (by omega)]
    rcases e with ⟨i|u,v|o⟩ <;>
      simp [H,compress,padWeight,lift,T,A,mem_subtype]
  rw [classCut,dite_eq_left hj]
  apply card_le_card_of_injOn lift _ hinj.injOn
  intro e he
  obtain ⟨ne,hs,ht⟩ := (mem_filter.mp he).2
  change H.padWeight T e ≠ 0 at ne
  rw [hw,G.padWeight_trim] at ne
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
  · split at ne <;> first | exact ne | contradiction
  · change H.padStart e.1 ≤ i at hs
    rcases e with ⟨u|u,v⟩
    · simp [lift,padStart]
    · have hne := u.property
      simp only [lift,H,A,compress,padStart,Prod.map,Sum.map_inr,requireThrough_level] at hs hne ⊢
      split_ifs at hs ⊢ <;> omega
  · change i < H.padEnd e.2 at ht
    rcases e with ⟨u,v|v⟩
    · have hne := v.property
      simp only [lift,H,A,compress,padEnd,Prod.map,Sum.map_inl,requireThrough_level] at ht hne ⊢
      split_ifs at ht ⊢ <;> omega
    · simp only [lift,padEnd,Prod.map,Sum.map_inr] at ht ⊢
      split <;> omega

omit [Fintype I] [Fintype O] [Fintype V] [DecidableEq K] in
theorem adjacent_weight (hd : 2 ≤ d) (U : Finset V) (e : PadEdge I O V) :
    G.adjacent.padWeight U e =
      if G.padStart e.1+1 = G.padEnd e.2 then G.padWeight U e else 0 := by
  rw [← G.trim_top hd,G.padWeight_trim]
  have hc := G.padWeight_forward U e
  have he : G.padEnd e.2 ≤ d := by
    rcases e.2 with v|o
    · exact (G.below v).le
    exact le_rfl
  split_ifs <;> first | rfl | by_contra h; apply hc at h; omega | exact (by omega)

theorem cut_le_layer_add (hd : 2 ≤ d) (i : ℕ) :
    (G.cutCount univ i : ℝ) ≤ G.adjacent.layer univ i +
      ((G.wires univ : ℝ) - G.adjacent.wires univ) := by
  rw [← G.adjacent.layered_cut_eq_layer G.isLayered_adjacent i,← G.adjacent.labelCount_eq univ,
    ← G.labelCount_eq univ]
  rw [← add_sub_assoc, le_sub_iff_add_le]
  norm_cast
  simp only [cutCount,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [G.adjacent_weight hd univ e]
  have hs : G.adjacent.padStart e.1 = G.padStart e.1 := by cases e.1 <;> rfl
  have ht : G.adjacent.padEnd e.2 = G.padEnd e.2 := by cases e.2 <;> rfl
  rw [hs,ht]
  by_cases hl : G.padStart e.1+1 = G.padEnd e.2
  · rw [ite_eq_left hl]
  · rw [ite_eq_right hl]
    simp only [ne_eq,not_true_eq_false,false_and,ite_false,add_zero,zero_add]
    by_cases hw : G.padWeight univ e = 0
    · simp [hw]
    simp [hw]
    split <;> omega

end FourierEndpoint.WireNetwork.Net
