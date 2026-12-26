import WireSharp
import WireSeries

namespace FourierEndpoint.WireNetwork.Net

open Finset Marked

variable {K I O V : Type} [Field K] {d : ℕ} (G : Net K I O V d)

structure Separates (U B : Finset V) (L : V → Prop) : Prop where
  direct : G.direct = 0
  external : ∀ v ∈ U, v ∉ B → L v → ∀ i, G.forward.external v i = 0
  sink : ∀ v ∈ U, v ∉ B → ¬ L v → ∀ o, G.sink o v = 0
  edge : ∀ v ∈ U, v ∉ B → L v → ∀ u ∈ U, u ∉ B → ¬ L u → G.forward.edge v u = 0

variable [Fintype O] [DecidableEq K] [DecidableEq V]

omit [DecidableEq V] in
theorem separated_transfer_zero {U B : Finset V} {L : V → Prop} (sep : G.Separates U B L)
    (W : Finset V) (sub : W ⊆ U) (avoid : ∀ v ∈ W, v ∉ B) :
    (G.withTags U).transfer W = 0 := by
  have dead (v : V) (hv : v ∈ W) (hl : L v) (i : I) :
      (G.withTags U).forward.signal W v i = 0 := by
    induction hn : G.forward.level v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      rw [Side.signal_eq]
      have hz : (G.withTags U).forward.external v i = 0 := by
        simp [withTags, sep.external v (sub hv) (avoid v hv) hl i]
      rw [hz, zero_add]
      apply sum_eq_zero
      intro u hu
      by_cases he : G.forward.edge v u = 0
      · simp [withTags, he]
      have hl' : L u := by
        by_contra hn'
        exact he (sep.edge v (sub hv) (avoid v hv) hl u (sub hu) (avoid u hu) hn')
      rw [ih (G.forward.level u) (by rw [← hn]; exact G.forward.earlier v u he) u hu hl' rfl,
        mul_zero]
  apply Matrix.ext
  intro o i
  rw [transfer, Matrix.of_apply, Matrix.zero_apply]
  have hz : (G.withTags U).direct o i = 0 := by simp [withTags, sep.direct]
  rw [hz, zero_add]
  apply sum_eq_zero
  intro v hv
  by_cases hl : L v
  · rw [dead v hv hl, mul_zero]
  · simp [withTags, sep.sink v (sub hv) (avoid v hv) hl o]

variable [Fintype I]

theorem separator_resolution {U B : Finset V} {L : V → Prop} (sep : G.Separates U B L)
    (h : Fin (d-1)) :
    Resolves.{0,0,0,0}
      (fun t : ↥(tags ((G.withTags U).transfer U)) => t.val)
      (fun t => coeff ((G.withTags U).transfer U) t.val) h
      (G.outWires U h + (B.filter (fun v => G.tagIndex v ≠ h)).card) := by
  let C := G.withTags U
  let A := U.filter (fun v => G.tagIndex v = h)
  let W := U.filter (fun v => G.tagIndex v ≠ h)
  let T := W.filter (fun v => v ∈ B)
  let D := W.filter (fun v => v ∉ B)
  have sub : W ⊆ U := filter_subset _ _
  have sub' : D ⊆ W := filter_subset _ _
  have avoid (v : V) (hv : v ∈ W) : h ≠ G.tagIndex v := (mem_filter.mp hv).2.symm
  have hz : C.transfer D = 0 :=
    G.separated_transfer_zero sep D (sub'.trans sub) (fun _ hv => (mem_filter.mp hv).2)
  let g : V ⊕ V → ℕ := Sum.elim (G.backward.degree U) (fun _ => 1)
  let X := Sum.elim (C.backward.signal U) (C.backward.signal W)
  let Y := Sum.elim (C.forward.signal W) (C.forward.signal D)
  apply resolves_of_vecMulVec _ (A.disjSum T) g X Y
  · have hW := C.transfer_filter W (fun v => v ∈ B)
    rw [hz, add_zero] at hW
    rw [sum_disjSum]
    simp only [X, Y, Sum.elim_inl, Sum.elim_inr]
    rw [← hW]
    exact C.transfer_filter U (fun v => G.tagIndex v = h)
  · rintro (v | v) hv o t ht
    · have eq := (mem_filter.mp (inl_mem_disjSum.mp hv)).2
      rw [← eq]
      exact (G.backward_tag U U v o (Finsupp.mem_support_iff.mpr ht)
        _ (fun _ _ lt => lt.ne)).trans (G.outTag_at U v)
    · have hW := (mem_filter.mp (inr_mem_disjSum.mp hv)).1
      exact (G.backward_tag U W v o (Finsupp.mem_support_iff.mpr ht)
        _ (fun u hu _ => avoid u hu)).trans (G.outTag_other U v (avoid v hW))
  · rintro (v | v) hv i t ht
    · exact G.forward_tag U W v i (Finsupp.mem_support_iff.mpr ht)
        _ (fun u hu _ => avoid u hu)
    · exact G.forward_tag U D v i (Finsupp.mem_support_iff.mpr ht)
        _ (fun u hu _ => avoid u (sub' hu))
  · rw [sum_disjSum]
    simp only [g, Sum.elim_inl, Sum.elim_inr, sum_const, smul_eq_mul, mul_one]
    refine Nat.add_le_add le_rfl (card_le_card ?_)
    intro v hv
    obtain ⟨hw, hb⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hb, (mem_filter.mp hw).2⟩

noncomputable def separatorCost (U B : Finset V) (h : Fin (d-1)) : ℕ :=
  min (G.skipCost U h) (B.filter (fun v => G.tagIndex v ≠ h)).card

theorem price_separator_rank (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    {U B : Finset V} {L : V → Prop} (sep : G.Separates U B L) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) + ∑ h, (G.separatorCost U B h : ℝ) := by
  let a (h : Fin (d-1)) := G.outWires U h + G.separatorCost U B h
  have cuts (h : Fin (d-1)) :
      Resolves.{0,0,0,0}
        (fun t : ↥(tags ((G.withTags U).transfer U)) => t.val)
        (fun t => coeff ((G.withTags U).transfer U) t.val) h (a h) := by
    unfold a separatorCost
    rcases le_total (G.skipCost U h) (B.filter (fun v => G.tagIndex v ≠ h)).card with h₁ | h₂
    · rw [min_eq_left h₁]
      exact G.level_resolution U h
    · rw [min_eq_right h₂]
      exact G.separator_resolution sep h
  have main := sharp hd p cap
    (fun t : ↥(tags ((G.withTags U).transfer U)) => t.val)
    (fun t => coeff ((G.withTags U).transfer U) t.val)
    (G.sourceWires U) a (G.transfer_tag_pos U) (G.transfer_mass U) cuts
  rw [coeff_sum, G.withTags_transfer] at main
  let f := fun j : Option (Fin (d-1)) => j.elim (G.sourceWires U) a
  have card : Fintype.card (Option (Fin (d-1))) = d := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have he : ∑ j, f j = G.wires U + ∑ h, G.separatorCost U B h := by
    rw [Fintype.sum_option]
    change G.sourceWires U + ∑ h, (G.outWires U h + G.separatorCost U B h) = _
    rw [sum_add_distrib, ← add_assoc, G.wire_budget]
  have bound : p.value (G.transfer U)^d ≤ ∏ j, (f j : ℝ) := by
    rw [Fintype.prod_option]
    exact main
  have h := price_of_volume G.depth card (p.unit.pos _) (fun j => (f j : ℝ))
    (fun _ => Nat.cast_nonneg _) bound
  rwa [← Nat.cast_sum, he, Nat.cast_add, Nat.cast_sum] at h

omit [Fintype O] [Fintype I] [DecidableEq K] [DecidableEq V] in
theorem separator_count (B : Finset V) :
    ∑ h, (B.filter (fun v => G.tagIndex v ≠ h)).card = (d-2) * B.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have each (v : V) : ∑ h, (if G.tagIndex v ≠ h then 1 else 0) = d-2 := by
    rw [← card_filter]
    have e : univ.filter (fun h => G.tagIndex v ≠ h) = univ.erase (G.tagIndex v) := by
      ext h
      simp [ne_comm]
    rw [e, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.sub_sub]
  simp_rw [each]
  rw [sum_const, smul_eq_mul, Nat.mul_comm]

theorem price_separator (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    {U B : Finset V} {L : V → Prop} (sep : G.Separates U B L) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) + ((d : ℝ)-2) * B.card := by
  refine (G.price_separator_rank hd p cap sep).trans (add_le_add le_rfl ?_)
  have h : ∑ k, G.separatorCost U B k ≤ (d-2) * B.card := by
    rw [← G.separator_count B]
    exact sum_le_sum fun _ _ => min_le_right _ _
  rw [← Nat.cast_sum, ← Nat.cast_ofNat (n:=2), ← Nat.cast_sub hd, ← Nat.cast_mul]
  exact Nat.cast_le.mpr h

end FourierEndpoint.WireNetwork.Net

namespace FourierEndpoint.WireNetwork.Net

open Finset

variable {K I O J V W : Type} [Field K] [DecidableEq K] [Fintype I] {d e : ℕ}
    (G : Net K I O V d) (F : Net K J I W e) (z : I → K)

def seriesCut (W V : Type) (z : I → K) : Finset (W ⊕ I ⊕ V) :=
  (nz z).map ⟨fun i => .inr (.inl i), by intro a b h; simpa using h⟩

def seriesLate : W ⊕ I ⊕ V → Prop
  | .inl _ => False
  | .inr _ => True

theorem series_separates (U : Finset (W ⊕ I ⊕ V)) :
    (G.series F z).Separates U (seriesCut W V z) seriesLate := by
  have hz (i : I) (hi : Sum.inr (Sum.inl i) ∉ seriesCut W V z) : z i = 0 := by
    by_contra ne
    exact hi (mem_map.mpr ⟨i, (mem_nz z i).mpr ne, rfl⟩)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro (w | i | v) _ hb hl j
    · exact False.elim hl
    · change z i * F.direct i j = 0
      rw [hz i hb, zero_mul]
    · rfl
  · rintro (w | iv) _ _ hl o
    · rfl
    · exact False.elim (hl trivial)
  · rintro (w | i | v) _ hb hl x _ _ hx
    · exact False.elim hl
    · rcases x with u | ju
      · change z i * F.sink i u = 0
        rw [hz i hb, zero_mul]
      · exact False.elim (hx trivial)
    · rcases x with u | ju
      · rfl
      · exact False.elim (hx trivial)

theorem card_seriesCut (W V : Type) : (seriesCut W V z).card = nnz z := card_map _

end FourierEndpoint.WireNetwork.Net
