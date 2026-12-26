import WireGram
import WireDenseOptimum

namespace FourierEndpoint.WireNetwork

open Finset Marked

namespace Net

variable {K I O J L V W : Type} [Field K] {d e : ℕ}
    (G : Net K I O V d) (F : Net K L J W e) (B : Matrix I J K)

abbrev sandwich :=
  (G.series (Dense.completeNet (d := 1) (by decide) B) 1).series F 1

theorem sandwich_second_skip (U : Finset (W ⊕ J ⊕ Empty ⊕ I ⊕ V))
    (h : Fin (e + (1 + d) - 1)) (hh : h.val = e) :
    (G.sandwich F B).skipMatrix U h = 0 := by
  have before (x : W ⊕ J ⊕ Empty ⊕ I ⊕ V) (hx : (G.sandwich F B).tagIndex x < h) :
      (∃ w, x = .inl w) ∨ ∃ j, x = .inr (.inl j) := by
    rcases x with w | j | emp | i | v
    · exact .inl ⟨w,rfl⟩
    · exact .inr ⟨j,rfl⟩
    · exact emp.elim
    · change e + 1 - 1 < h.val at hx
      omega
    · change e + (1 + G.forward.level v) - 1 < h.val at hx
      omega
  have after (x : W ⊕ J ⊕ Empty ⊕ I ⊕ V) (hx : h < (G.sandwich F B).tagIndex x) :
      ∃ v, x = .inr (.inr (.inr (.inr v))) := by
    rcases x with w | j | emp | i | v
    · change h.val < F.forward.level w - 1 at hx
      have := F.below w
      omega
    · change h.val < e - 1 at hx
      omega
    · exact emp.elim
    · change h.val < e + 1 - 1 at hx
      omega
    · exact ⟨v, rfl⟩
  ext row col
  rcases row with o | b
  · rcases col with j | a
    · rfl
    · rcases before a.val (mem_filter.mp a.property).2 with ⟨w, hw⟩ | ⟨j, hj⟩
      · rw [skipMatrix, hw]
        rfl
      · rw [skipMatrix, hj]
        rfl
  · obtain ⟨v, hv⟩ := after b.val (mem_filter.mp b.property).2
    rcases col with j | a
    · rw [skipMatrix, hv]
      rfl
    · rcases before a.val (mem_filter.mp a.property).2 with ⟨w, hw⟩ | ⟨j, hj⟩
      · rw [skipMatrix, hw, hv]
        rfl
      · rw [skipMatrix, hj, hv]
        rfl

variable [Fintype W] [Fintype V] [Fintype I] [Fintype J]

theorem sandwich_transfer [DecidableEq I] [DecidableEq J] :
    (G.sandwich F B).transfer univ = G.transfer univ * B * F.transfer univ := by
  rw [sandwich, series_transfer, series_transfer, Dense.complete_transfer]
  simp

variable [Fintype O] [DecidableEq K]

omit [Fintype J] in
theorem series_outWires (H : Net K L I W e) (z : I → K)
    (h : Fin (e+d-1)) (hh : h.val = e-1) :
    (G.series H z).outWires univ h = G.sourceWires univ := by
  have h₀ (w : W) : (G.series H z).tagIndex (.inl w) ≠ h := by
    intro eq
    have eq' : H.forward.level w - 1 = h.val := congrArg Fin.val eq
    have := H.forward.pos w
    have := H.below w
    omega
  have h₁ (i : I) : (G.series H z).tagIndex (.inr (.inl i)) = h := Fin.ext hh.symm
  have h₂ (v : V) : (G.series H z).tagIndex (.inr (.inr v)) ≠ h := by
    intro eq
    have eq' : e + G.forward.level v - 1 = h.val := congrArg Fin.val eq
    have := G.forward.pos v
    have := H.depth
    omega
  rw [outWires, sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [h₀,h₁,h₂,↓reduceIte,sum_const_zero,zero_add,add_zero]
  simp only [Side.degree, Side.parents, nnz, nz, card_filter, sourceWires, bypass]
  simp only [backward, series, seriesSink,
    seriesEdge, Fintype.sum_sum_type, ne_eq, not_true_eq_false, ↓reduceIte, sum_const_zero,
    zero_add, sum_add_distrib]
  exact congrArg₂ Nat.add sum_comm sum_comm

theorem sandwich_outWires (h : Fin (e + (1 + d) - 1)) (hh : h.val = e-1) :
    (G.sandwich F B).outWires univ h = entries B := by
  rw [sandwich, series_outWires _ _ _ _ hh]
  simp only [sourceWires, bypass, nnz, nz, card_filter, series, seriesSource,
    Fintype.sum_sum_type, Dense.completeNet, Matrix.zero_apply, ne_eq, not_true_eq_false,
    Pi.one_apply, one_mul, ↓reduceIte, sum_const_zero, zero_add, add_zero, entries]
  simp

theorem sandwich_wires [Fintype L] :
    (G.sandwich F B).wires univ ≤ G.wires univ + entries B + F.wires univ := by
  refine (series_wires _ _ _).trans (Nat.add_le_add_right ((series_wires _ _ _).trans ?_) _)
  simp [Dense.completeNet, wires, inside, bypass, entries]

end Net

end FourierEndpoint.WireNetwork
