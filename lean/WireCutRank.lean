import WirePadCount
import Mathlib.LinearAlgebra.Matrix.Rank

namespace FourierEndpoint.WireNetwork.Net

open Finset

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

private def cutRow [DecidableEq I] (U : Finset V) : I ⊕ V → I → K
  | .inl i => Pi.single i 1
  | .inr v => G.forward.signal U v

private theorem row_mem_of_entries [DecidableEq I] (P : Submodule K (I → K))
    (x : I → K) (h : ∀ i, x i ≠ 0 → Pi.single i (1 : K) ∈ P) : x ∈ P := by
  have ht : x = ∑ i, x i • (Pi.single i (1 : K) : I → K) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ht]
  apply P.sum_mem
  intro i _
  by_cases hz : x i = 0
  · rw [hz, zero_smul]
    exact P.zero_mem
  exact P.smul_mem _ (h i hz)

theorem rank_le_cutCount (U : Finset V) (j : ℕ) (hj : j < d) :
    (G.transfer U).rank ≤ G.cutCount U j := by
  classical
  let C := univ.filter fun e : PadEdge I O V =>
    G.padWeight U e ≠ 0 ∧ G.padStart e.1 ≤ j ∧ j < G.padEnd e.2
  let rows := fun e : C => G.cutRow U e.val.1
  let P := Submodule.span K (Set.range rows)
  have gen (s : I ⊕ V) (t : V ⊕ O) (hw : G.padWeight U (s,t) ≠ 0)
      (hs : G.padStart s ≤ j) (ht : j < G.padEnd t) : G.cutRow U s ∈ P :=
    Submodule.subset_span ⟨⟨(s,t), mem_filter.mpr ⟨mem_univ _, hw, hs, ht⟩⟩, rfl⟩
  have propagate (v : V) (hv : v ∈ U) (hl : j < G.forward.level v) :
      G.forward.signal U v ∈ P := by
    induction hn : G.forward.level v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      have eq : G.forward.signal U v =
          G.forward.external v + ∑ u ∈ U, G.forward.edge v u • G.forward.signal U u := by
        ext i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G.forward.signal_eq U v i]
      rw [eq]
      apply P.add_mem
      · apply row_mem_of_entries
        intro i hi
        exact gen (.inl i) (.inl v) (by simpa [padWeight, hv] using hi) (Nat.zero_le j) hl
      apply P.sum_mem
      intro u hu
      by_cases h : G.forward.edge v u = 0
      · rw [h, zero_smul]
        exact P.zero_mem
      apply P.smul_mem
      rcases le_or_gt (G.forward.level u) j with hu' | hu'
      · exact gen (.inr u) (.inl v) (by simpa [padWeight, hu, hv] using h) hu' hl
      exact ih _ (hn ▸ G.forward.earlier v u h) u hu hu' rfl
  have sub : Submodule.span K (Set.range (G.transfer U).row) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨o,rfl⟩
    have eq : (G.transfer U).row o =
        G.direct o + ∑ v ∈ U, G.sink o v • G.forward.signal U v := by
      ext i
      simp [Matrix.row, transfer, Finset.sum_apply]
    rw [eq]
    apply P.add_mem
    · apply row_mem_of_entries
      intro i hi
      exact gen (.inl i) (.inr o) hi (Nat.zero_le j) hj
    apply P.sum_mem
    intro v hv
    by_cases h : G.sink o v = 0
    · rw [h, zero_smul]
      exact P.zero_mem
    apply P.smul_mem
    rcases le_or_gt (G.forward.level v) j with hl | hl
    · exact gen (.inr v) (.inr o) (by simpa [padWeight, hv] using h) hl hj
    exact propagate v hv hl
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans
    ((finrank_range_le_card (R := K) rows).trans (Fintype.card_coe C).le)

end FourierEndpoint.WireNetwork.Net
