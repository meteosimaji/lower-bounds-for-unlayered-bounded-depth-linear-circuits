import WireSkipCounts

namespace FourierEndpoint.WireNetwork
open Finset
variable {K I O V : Type*} {d : ℕ}
namespace Net
variable [CommRing K] [DecidableEq K] [Fintype I] [Fintype O]
    (G : Net K I O V d)

/-- Number of wires strictly skipping a level, grouped by source level.
All direct wires are counted at source level zero. -/
def kAt (U : Finset V) (j : ℕ) : ℕ :=
  if j = 0 then G.bypass +
    ∑ v ∈ U, if G.forward.level v = 1 then 0 else nnz (G.forward.external v)
  else ∑ v ∈ U, if G.forward.level v = j then G.backward.skipDegree U v else 0

theorem skipInside_source_count (U : Finset V) :
    G.skipInside U =
      (∑ v ∈ U, if G.forward.level v = 1 then 0 else nnz (G.forward.external v)) +
      ∑ v ∈ U, G.backward.skipDegree U v := by
  have hsum : ∑ v ∈ U, (G.forward.skipDegree U v +
      (if G.forward.level v + 1 = d then 0 else nnz (G.backward.external v))) =
      G.skipInside U := by
    have h := G.skipInside_add_adjacent U
    unfold inside at h
    rw [G.backward_adjacent] at h
    change G.skipInside U + (∑ v ∈ U, (G.forward.adjacent.degree U v + nnz (G.backward.adjacent.external v))) = _ at h
    have H : ∀ v, G.forward.skipDegree U v +
      (if G.forward.level v + 1 = d then 0 else nnz (G.backward.external v)) +
      (G.forward.adjacent.degree U v + nnz (G.backward.adjacent.external v)) =
      G.forward.degree U v + nnz (G.backward.external v) := by
      intro v
      have he := G.forward.skipDegree_add_adjacent U v
      have hlev : G.backward.level v = 1 ↔ G.forward.level v + 1 = d := by
        change d - G.forward.level v = 1 ↔ _
        have := G.below v
        omega
      by_cases hh : G.forward.level v + 1 = d
      · have hb := hlev.mpr hh
        simp only [hh,ite_true,add_zero,Side.adjacent,hb]
        -- leave the degree opaque
        change G.forward.skipDegree U v +
          (G.forward.adjacent.degree U v + nnz (G.backward.external v)) = _
        omega
      · have hb : G.backward.level v ≠ 1 := fun h => hh (hlev.mp h)
        have hz : nnz (G.backward.adjacent.external v) = 0 := by
          simp [Side.adjacent,hb,nnz,nz]
        simp only [hh,ite_false,hz,add_zero]
        omega
    have hs := sum_congr (s₁ := U) rfl (fun v _ => H v)
    rw [sum_add_distrib] at hs
    omega
  rw [← hsum, sum_add_distrib]
  simp only [Side.skipDegree_eq, sum_add_distrib]
  have hsink : ∀ v, (if G.backward.level v = 1 then 0 else nnz (G.backward.external v)) =
      (if G.forward.level v + 1 = d then 0 else nnz (G.backward.external v)) := by
    intro v
    have hb := G.below v
    have he : G.backward.level v = 1 ↔ G.forward.level v + 1 = d := by
      change d - G.forward.level v = 1 ↔ _
      omega
    simp [he]
  simp only [hsink]
  have hedge :
    (∑ v ∈ U, (U.filter fun u => G.forward.edge v u ≠ 0 ∧
      G.forward.level u + 1 ≠ G.forward.level v).card) =
    ∑ v ∈ U, (U.filter fun u => G.backward.edge v u ≠ 0 ∧
      G.backward.level u + 1 ≠ G.backward.level v).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    have hb := G.below v
    have hc := G.below u
    change (if G.forward.edge u v ≠ 0 ∧ G.forward.level v + 1 ≠ G.forward.level u then 1 else 0) =
      (if G.forward.edge u v ≠ 0 ∧ d - G.forward.level u + 1 ≠ d - G.forward.level v then 1 else 0)
    congr 1
    apply propext
    have eq : G.forward.level v + 1 = G.forward.level u ↔
      d - G.forward.level u + 1 = d - G.forward.level v := by omega
    simp [eq]
  rw [hedge]
  omega

theorem sum_kAt (hd : 2 ≤ d) (U : Finset V) :
    (∑ j ∈ range (d-1), G.kAt U j) = G.bypass + G.skipInside U := by
  classical
  have hz : 0 ∈ range (d-1) := mem_range.mpr (by omega)
  rw [← sum_erase_add _ _ hz, kAt]
  simp only [ite_true]
  have he : ∑ j ∈ (range (d-1)).erase 0, G.kAt U j =
      ∑ v ∈ U, G.backward.skipDegree U v := by
    calc
      _ = ∑ j ∈ (range (d-1)).erase 0, ∑ v ∈ U,
          if G.forward.level v = j then G.backward.skipDegree U v else 0 := by
        apply sum_congr rfl
        intro j hj
        simp [kAt,(mem_erase.mp hj).1]
      _ = ∑ v ∈ U, ∑ j ∈ (range (d-1)).erase 0,
          if G.forward.level v = j then G.backward.skipDegree U v else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro v hv
        by_cases h : G.forward.level v < d-1
        · have hm : G.forward.level v ∈ (range (d-1)).erase 0 :=
            mem_erase.mpr ⟨by have := G.forward.pos v; omega, mem_range.mpr h⟩
          rw [sum_eq_single_of_mem (G.forward.level v) hm]
          · simp
          · intro j _ hj
            simp [Ne.symm hj]
        · have hb := G.below v
          have he : G.forward.level v + 1 = d := by omega
          have hz : G.backward.skipDegree U v = 0 := by
            rw [Side.skipDegree_eq]
            have hlev : G.backward.level v = 1 := by
              change d - G.forward.level v = 1
              omega
            simp only [hlev,ite_true,zero_add]
            apply card_eq_zero.mpr
            apply filter_eq_empty_iff.mpr
            intro u _ hu
            have hp := G.backward.pos u
            have hr := G.backward.earlier v u hu.1
            omega
          simp [hz]
  rw [he, G.skipInside_source_count]
  omega

end Net
end FourierEndpoint.WireNetwork
