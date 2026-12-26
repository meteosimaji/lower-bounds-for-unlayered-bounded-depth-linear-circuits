import WireSeries
import WireSharp

namespace FourierEndpoint.WireNetwork.Net

open Finset

variable {K I O J V W : Type} [Field K] {d e : ℕ}
    (G : Net K I O V d) (F : Net K J I W e) (z : I → K)

theorem series_skipMatrix_zero (U : Finset (W ⊕ I ⊕ V))
    (h : Fin (e + d - 1)) (hh : h.val = e-1) :
    (G.series F z).skipMatrix U h = 0 := by
  have before (x : W ⊕ I ⊕ V) (hx : (G.series F z).tagIndex x < h) :
      ∃ w, x = .inl w := by
    change seriesLevel G F x - 1 < h.val at hx
    rcases x with w | i | v
    · exact ⟨w, rfl⟩
    · simp only [seriesLevel] at hx
      omega
    · simp only [seriesLevel] at hx
      omega
  have after (x : W ⊕ I ⊕ V) (hx : h < (G.series F z).tagIndex x) :
      ∃ v, x = .inr (.inr v) := by
    change h.val < seriesLevel G F x - 1 at hx
    rcases x with w | i | v
    · simp only [seriesLevel] at hx
      have := F.below w
      omega
    · simp only [seriesLevel] at hx
      omega
    · exact ⟨v, rfl⟩
  ext row col
  rcases row with o | b
  · rcases col with j | a
    · rfl
    · obtain ⟨w, hw⟩ := before a.val (mem_filter.mp a.property).2
      rw [skipMatrix, hw]
      rfl
  · obtain ⟨v, hv⟩ := after b.val (mem_filter.mp b.property).2
    rcases col with j | a
    · rw [skipMatrix, hv]
      rfl
    · obtain ⟨w, hw⟩ := before a.val (mem_filter.mp a.property).2
      rw [skipMatrix, hw, hv]
      rfl

theorem series_skip_rank [Fintype J] (U : Finset (W ⊕ I ⊕ V))
    (h : Fin (e + d - 1)) (hh : h.val = e-1) :
    ((G.series F z).skipMatrix U h).rank = 0 := by
  rw [G.series_skipMatrix_zero F z U h hh, Matrix.rank_zero]

private def seriesCast {m : ℕ} (eq : d + d = m) : Net K O O (V ⊕ I ⊕ V) m :=
  eq ▸ G.series G.reversed z

def gramNet : Net K O O (V ⊕ I ⊕ V) (2*d) :=
  G.seriesCast z (two_mul d).symm

theorem gram_skip_rank [Fintype O] (U : Finset (V ⊕ I ⊕ V))
    (h : Fin (2*d - 1)) (hh : h.val = d-1) :
    ((G.gramNet z).skipMatrix U h).rank = 0 := by
  suffices ∀ {m : ℕ} (eq : d + d = m) (x : Fin (m-1)), x.val = d-1 →
      ((G.seriesCast z eq).skipMatrix U x).rank = 0 from this _ h hh
  intro m eq
  subst m
  exact G.series_skip_rank G.reversed z U

variable [Fintype V] [Fintype I]

theorem gram_transfer [DecidableEq I] :
    (G.gramNet z).transfer univ =
      G.transfer univ * Matrix.diagonal z * (G.transfer univ).transpose := by
  rw [← G.reversed_transfer univ, ← G.series_transfer G.reversed z]
  suffices ∀ {m : ℕ} (eq : d + d = m), (G.seriesCast z eq).transfer univ =
      (G.series G.reversed z).transfer univ from this (two_mul d).symm
  intro m eq
  subst m
  rfl

variable [Fintype O] [DecidableEq K]

theorem gram_wires :
    (G.gramNet z).wires univ ≤ 2 * G.wires univ := by
  suffices ∀ {m : ℕ} (eq : d + d = m), (G.seriesCast z eq).wires univ ≤
      2 * G.wires univ from this (two_mul d).symm
  intro m eq
  subst m
  rw [two_mul]
  have hw := G.series_wires G.reversed z
  rw [G.reversed_wires] at hw
  exact hw

omit [Fintype V] [DecidableEq K] in
theorem skipCost_sum_le_of_zero (U : Finset V) (h : Fin (d-1))
    (h0 : (G.skipMatrix U h).rank = 0) :
    ∑ k, (G.skipCost U k : ℝ) ≤ ((d : ℝ) - 2) * ↑(min (Fintype.card I) (Fintype.card O)) := by
  let m := min (Fintype.card I) (Fintype.card O)
  have hd : 2 ≤ d := by have := h.isLt; omega
  have hz : G.skipCost U h = 0 := by simp [skipCost, h0]
  rw [← add_sum_erase _ _ (mem_univ h), hz, Nat.cast_zero, zero_add]
  refine le_trans (b := ∑ _k ∈ univ.erase h, (m : ℝ))
    (sum_le_sum fun _ _ => Nat.cast_le.mpr (min_le_left _ _)) ?_
  rw [sum_const, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.sub_sub, Nat.cast_sub hd, Nat.cast_ofNat]

end FourierEndpoint.WireNetwork.Net
