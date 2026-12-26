import WireCutPacking

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

omit [Fintype I] [Fintype O] [Fintype V] [DecidableEq K] in
theorem compressed_adjacent (U : Finset V) (j p : ℕ) (hj : j+1 < d)
    (hp : p = d-1 ∨ (p = d-2 ∧ G.BoundaryAdjacent)) (hjp : j < p) :
    let H := (G.requireThrough j).compress (j+1) (by omega) hj
    let T := U.subtype fun v => (G.requireThrough j).forward.level v ≠ j+1
    ∀ e : PadEdge I O ((G.requireThrough j).Omit (j+1)), H.padWeight T e ≠ 0 →
      ∀ a ∈ ((range (d-1)).erase j \ Ico (j+1) p),
        H.padStart e.1 ≤ a → a < H.padEnd e.2 → H.padEnd e.2 = H.padStart e.1 + 1 := by
  intro H T e he a ha hstart hend
  simp only [mem_sdiff,mem_erase,mem_range,mem_Ico] at ha
  rcases e with ⟨i|u,v|o⟩
  · have ne := v.property
    have pos := G.forward.pos v.val
    have lt := G.below v.val
    simp only [padWeight,H,compress,requireThrough_external] at he
    simp only [H,compress,padStart,padEnd,requireThrough_level] at hstart hend ne ⊢
    split_ifs at he <;> try contradiction
    split_ifs at hend ⊢ <;> omega
  · simp only [padWeight,H,compress,requireThrough_direct] at he
    simp only [padStart,padEnd] at hstart hend ⊢
    rcases hp with h | ⟨h,hb⟩
    · split at he <;> first | contradiction | omega
    · simp [hb.direct] at he
  · have nu := u.property
    have nv := v.property
    have earlier := G.forward.earlier v.val u.val
    have lt := G.below v.val
    simp only [padWeight,H,compress,requireThrough_edge] at he
    simp only [H,compress,padStart,padEnd,requireThrough_level] at hstart hend nu nv ⊢
    split_ifs at he <;> try contradiction
    specialize earlier he
    split_ifs at hstart hend ⊢ <;> omega
  · have nu := u.property
    have lt := G.below u.val
    simp only [padWeight,H,compress,requireThrough_sink] at he
    simp only [H,compress,padStart,padEnd,requireThrough_level] at hstart hend nu ⊢
    split_ifs at he <;> try contradiction
    rcases hp with h | ⟨h,hb⟩
    · split_ifs at hstart ⊢ <;> omega
    · have := hb.sink o u.val he
      split_ifs at hstart ⊢ <;> omega

theorem otherCuts_suffix (U : Finset V) (j p : ℕ) (hj : j+1 < d)
    (hp : p = d-1 ∨ (p = d-2 ∧ G.BoundaryAdjacent)) (hjp : j < p) :
    (G.otherCuts U j : ℝ) ≤ ((p-(j+1) : ℕ) : ℝ)^(p-(j+1)) *
        ((G.wires U : ℝ) / ((d-2 : ℕ) : ℝ))^(d-2) := by
  classical
  let H := (G.requireThrough j).compress (j+1) (by omega) hj
  let T := U.subtype fun v => (G.requireThrough j).forward.level v ≠ j+1
  let L := (range (d-1)).erase j
  let B := Ico (j+1) p
  have sub : B ⊆ L := by
    intro i hi
    simp only [B,L,mem_erase,mem_range,mem_Ico] at hi ⊢
    omega
  have hl : L.card = d-2 := by
    rw [show L = (range (d-1)).erase j from rfl, card_erase_of_mem (mem_range.mpr (by omega)),
      card_range]
    omega
  have hb : B.card = p-(j+1) := Nat.card_Ico _ _
  have hc (i : ℕ) : G.classCut U j i = H.cutCount T i := dite_eq_left hj
  have hw (i : ℕ) (hi : i ∉ L \ B) :
      (∑ a ∈ L \ B, (G.classCut U j a : ℝ)) + G.classCut U j i ≤ (G.wires U : ℝ) := by
    simp_rw [hc]
    exact_mod_cast (H.disjoint_cuts T _ i hi (G.compressed_adjacent U j p hj hp hjp)).trans
      (G.compressed_first_wires_le j hj U)
  have hA := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (hw j (fun he => (mem_erase.mp (mem_sdiff.mp he).1).1 rfl))
  have hB (i : ℕ) (hi : i ∈ B) := hw i (fun he => (mem_sdiff.mp he).2 hi)
  have h := packet_product sub (fun i => (G.classCut U j i : ℝ)) _ (fun _ => Nat.cast_nonneg _)
    hA hB
  rw [hl,hb] at h
  rw [otherCuts, Nat.cast_prod]
  exact h

end FourierEndpoint.WireNetwork.Net
