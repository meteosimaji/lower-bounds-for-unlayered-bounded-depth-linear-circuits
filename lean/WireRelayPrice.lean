import WireRelayCount
import WireFirstSkipBridge

/-! Interior skips. After the relay chains every wire that skips a level
joins two interior vertices, so the classes `j = 0` and `j = d-2` of the
first-skip decomposition are empty and only `d-3` classes pay the error
term. -/
namespace FourierEndpoint.WireNetwork.Net
open Finset

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}

section Boundary
variable [CommRing K] (H : Net K I O V d)

/-- No wire starting at an input or ending at an output skips a level. -/
structure BoundaryAdjacent : Prop where
  source : ∀ v i, H.forward.external v i ≠ 0 → H.forward.level v = 1
  sink : ∀ o v, H.sink o v ≠ 0 → H.forward.level v + 1 = d
  direct : H.direct = 0

variable {H}

/-- Trimming below level `1` removes nothing. -/
theorem BoundaryAdjacent.trim_one (hb : H.BoundaryAdjacent) : H.trim 1 = H.trim 0 := by
  have hs := hb.source
  have hk := hb.sink
  have hdir := hb.direct
  rw [H.trim_zero]
  rcases H with ⟨depth, ⟨level, pos, external, edge, earlier⟩, below, sink, direct⟩
  simp only at hs hk hdir
  subst hdir
  simp only [trim, Side.trim]
  congr 1
  · congr 1
    · funext v i
      by_cases h : external v i = 0
      · simp [h]
      · simp [hs v i h]
    · funext v x
      have := pos x
      rw [rif_pos (by intro c; omega)]
  · funext o x
    have := pos x
    rw [rif_pos (by intro c; omega)]
  · funext o i
    simp

/-- Trimming below level `d-1` removes nothing more than below `d-2`. -/
theorem BoundaryAdjacent.trim_last (hb : H.BoundaryAdjacent) (hd : 3 ≤ d) :
    H.trim (d-2+1) = H.trim (d-2) := by
  have hs := hb.source
  have hk := hb.sink
  have hdir := hb.direct
  rcases H with ⟨depth, ⟨level, pos, external, edge, earlier⟩, below, sink, direct⟩
  simp only at hs hk hdir
  subst hdir
  simp only [trim, Side.trim]
  congr 1
  · congr 1
    · funext v i
      by_cases h0 : external v i = 0
      · simp [h0]
      · simp [hs v i h0]
    · funext v x
      by_cases h : edge v x = 0
      · simp [h]
      · have e := earlier v x h
        have b : level v < d := below v
        by_cases c : level x < d-2
        · have c' : level x < d-2+1 := by omega
          simp only [c, c', true_implies]
        · rw [rif_pos (by intro; omega), rif_pos (by intro; omega)]
  · funext o x
    by_cases h : sink o x = 0
    · simp [h]
    · have e := hk o x h
      rw [rif_pos (by intro; omega), rif_pos (by intro; omega)]
  · funext o i
    simp

end Boundary

section Price
variable [Field K] [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]

/-- **Refined first-skip bound.** If the classes in `Z` are empty, only the
other `d-1-|Z|` classes pay the error term. -/
theorem price_first_skip_except (G : Net K I O V d) (hd : 3 ≤ d)
    (p : TensorPrice K ℝ d) (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    (Z : Finset ℕ) (hZ : Z ⊆ range (d-1))
    (empty : ∀ j ∈ Z, G.trim (j+1) = G.trim j) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((d-1-Z.card : ℕ) : ℝ) * ((d-1 : ℕ) : ℝ) *
        ((Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  classical
  set B : ℕ → Matrix O I K := fun j => (G.trim j).transfer U - (G.trim (j+1)).transfer U
  have hB : ∀ j ∈ Z, B j = 0 := by
    intro j hj; simp only [B, empty j hj, sub_self]
  have hk0 : ∀ j ∈ Z, (G.skips U j : ℝ) = 0 := by
    intro j hj; simp [skips, empty j hj]
  have hcard : (range (d-1) \ Z).card = d-1-Z.card := by
    rw [card_sdiff_of_subset hZ, card_range]
  rw [← hcard]
  apply FirstSkip.aggregate (range (d-1) \ Z) d (by omega)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    (fun j => p.value (B j)) (fun j => (G.skips U j : ℝ))
    (fun _ _ => p.unit.pos _) (fun _ _ => Nat.cast_nonneg _)
    (A := p.value (G.adjacent.transfer U))
  · intro j hj
    have hj' : j ∈ range (d-1) := (mem_sdiff.mp hj).1
    calc p.value (B j) ^ d ≤ ((B j).rank : ℝ) * q.value (B j) ^ (d-1) := interpolate _
      _ ≤ (Fintype.card O : ℝ) * ((G.skips U j : ℝ) * (G.wires U : ℝ)^(d-2)) :=
          mul_le_mul (Nat.cast_le.mpr (B j).rank_le_card_height)
            (G.first_skip_short hd U q j hj') (pow_nonneg (q.unit.pos _) _) (Nat.cast_nonneg _)
      _ = (G.skips U j : ℝ) * ((Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2)) := by ring
  · rw [G.transfer_split (by omega) U]
    refine (p.unit.add _ _).trans (add_le_add le_rfl ?_)
    refine (value_sum_le p _ _).trans ?_
    rw [← sum_sdiff hZ]
    have : ∑ j ∈ Z, p.value (B j) = 0 := by
      apply sum_eq_zero; intro j hj; rw [hB j hj, p.unit.zero]
    simp only [B] at this ⊢
    rw [this, add_zero]
  · have hsum := G.sum_skips (by omega) U
    rw [← sum_sdiff hZ, sum_eq_zero hk0, add_zero] at hsum
    rw [hsum]
    have := G.adjacent.price_layered p G.isLayered_adjacent U
    linarith

variable [DecidableEq I] [DecidableEq O]

/-- **Main inequality with interior error.** For every circuit of depth
`d ≥ 3`, with `S' = S + (d-2)(|I|+N)`,
`d φ(M) ≤ S' + (d-1)(d-3) (N S'^(d-2))^(1/(d-1))`. -/
theorem price_relay (G : Net K I O V d) (hd : 3 ≤ d)
    (p : TensorPrice K ℝ d) (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤
      ((G.wires U + (d-2) * (Fintype.card I + Fintype.card O) : ℕ) : ℝ) +
      ((d-3 : ℕ) : ℝ) * ((d-1 : ℕ) : ℝ) *
        ((Fintype.card O : ℝ) *
          ((G.wires U + (d-2) * (Fintype.card I + Fintype.card O) : ℕ) : ℝ)^(d-2)) ^
            (1 / ((d-1 : ℕ) : ℝ)) := by
  have hb : G.relay.BoundaryAdjacent :=
    ⟨G.relay_source_level, fun o x h => G.relay_sink_level o x h, G.relay_direct⟩
  have h := G.relay.price_first_skip_except hd p q (relayActive (I:=I) (O:=O) (d:=d) U)
    interpolate {0, d-2}
    (by intro j hj; simp only [mem_insert, mem_singleton] at hj; rw [mem_range]; omega)
    (by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact hb.trim_one
      · exact hb.trim_last hd)
  rw [G.relay_transfer hd, G.relay_wires hd] at h
  rw [card_pair (by omega), show d-1-2 = d-3 by omega] at h
  exact h

end Price

end FourierEndpoint.WireNetwork.Net
