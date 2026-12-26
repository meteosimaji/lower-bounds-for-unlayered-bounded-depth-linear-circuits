import WireCutRank
import WireFirstSkipBridge

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

def classCut (U : Finset V) (j i : ℕ) : ℕ :=
  if hj : j+1 < d then
    ((G.requireThrough j).compress (j+1) (by omega) hj).cutCount
      (U.subtype fun v => (G.requireThrough j).forward.level v ≠ j+1) i
  else 0

def classRankCap (U : Finset V) (j : ℕ) : ℕ :=
  ((range (d-1)).image (G.classCut U j) ∪ {min (Fintype.card I) (Fintype.card O)}).min'
    (by exact ⟨_, mem_union_right _ (mem_singleton_self _)⟩)

def otherCuts (U : Finset V) (j : ℕ) : ℕ :=
  ∏ i ∈ (range (d-1)).erase j, G.classCut U j i

theorem classRankCap_le_endpoints (U : Finset V) (j : ℕ) :
    G.classRankCap U j ≤ min (Fintype.card I) (Fintype.card O) :=
  min'_le _ _ (mem_union_right _ (mem_singleton_self _))

theorem classRankCap_le_cut (U : Finset V) (j i : ℕ) (hi : i ∈ range (d-1)) :
    G.classRankCap U j ≤ G.classCut U j i :=
  min'_le _ _ (mem_union_left _ (mem_image_of_mem _ hi))

theorem classCut_le_wires (U : Finset V) (j i : ℕ) :
    G.classCut U j i ≤ G.wires U := by
  unfold classCut
  split
  · exact (cutCount_le_wires _ _ i).trans (G.compressed_first_wires_le j _ U)
  exact Nat.zero_le _

theorem classCut_le_skips (U : Finset V) (j : ℕ) (hj : j ∈ range (d-1)) :
    G.classCut U j j ≤ G.skips U j := by
  classical
  have hj' : j+1 < d := by have := mem_range.mp hj; omega
  rw [classCut, dite_eq_left hj', G.skips_eq_kAt U j hj']
  exact G.compressed_first_cutCount_le j hj' U

theorem classRankCap_le_skips (U : Finset V) (j : ℕ) (hj : j ∈ range (d-1)) :
    G.classRankCap U j ≤ G.skips U j :=
  (G.classRankCap_le_cut U j j hj).trans (G.classCut_le_skips U j hj)

theorem otherCuts_le (U : Finset V) (j : ℕ) (hj : j ∈ range (d-1)) :
    G.otherCuts U j ≤ G.wires U ^ (d-2) := by
  calc
    _ ≤ ∏ _i ∈ (range (d-1)).erase j, G.wires U :=
      Finset.prod_le_prod (fun i _ => G.classCut_le_wires U j i)
    _ = _ := by rw [prod_const, card_erase_of_mem hj, card_range, show d-1-1 = d-2 by omega]

theorem rank_and_volume (hd : 3 ≤ d) (U : Finset V) (q : TensorPrice K ℝ (d-1))
    (j : ℕ) (hj : j ∈ range (d-1)) :
    let B := (G.trim j).transfer U - (G.trim (j+1)).transfer U
    B.rank ≤ G.classRankCap U j ∧
    q.value B ^ (d-1) ≤ ((∏ i ∈ range (d-1), G.classCut U j i : ℕ) : ℝ) := by
  classical
  have hj' : j+1 < d := by have := mem_range.mp hj; omega
  let H := (G.requireThrough j).compress (j+1) (by omega) hj'
  let T := U.subtype (fun v => (G.requireThrough j).forward.level v ≠ j+1)
  have ht : H.transfer T = (G.trim j).transfer U - (G.trim (j+1)).transfer U := by
    rw [G.trim_difference_eq_firstMissing (by omega) U j hj']
    dsimp only [H,T]
    rw [compress_transfer]
    simp only [requireThrough_level, firstMissingTransfer]
  have hc (i : ℕ) : G.classCut U j i = H.cutCount T i := dite_eq_left hj'
  dsimp only
  rw [← ht]
  constructor
  · apply le_min'
    intro r hr
    rcases mem_union.mp hr with hi|he
    · obtain ⟨i,hiR,rfl⟩ := mem_image.mp hi
      rw [hc]
      exact H.rank_le_cutCount T i (mem_range.mp hiR)
    rw [mem_singleton.mp he]
    exact le_min (H.transfer T).rank_le_card_width (H.transfer T).rank_le_card_height
  · have hb := (H.pad T).price_volume q (H.pad_layered T) univ
    rw [H.pad_transfer T (by omega : 2 ≤ d-1)] at hb
    apply hb.trans
    apply Nat.cast_le.mpr
    unfold volume
    apply Finset.prod_le_prod
    intro i _
    rw [hc]
    exact H.pad_layer_le_cutCount T i (by omega)

end FourierEndpoint.WireNetwork.Net
