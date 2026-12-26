import WireSupport
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset

namespace FourierEndpoint.WireNetwork.Side

variable {K I V : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
  [DecidableEq V] (A : Side K I V)

noncomputable def supportOf (B : Finset V) : Finset I := by
  classical
  exact B.biUnion fun v => nz (A.signal univ v)

def excess (v : V) : ℕ :=
  A.degree univ v - 1

def generators (L : ℕ) : Finset V :=
  univ.filter fun v => L ≤ nnz (A.signal univ v) ∧ 2 ≤ A.degree univ v

omit [DecidableEq V] in
theorem mem_supportOf {B : Finset V} {i : I} :
    i ∈ A.supportOf B ↔ ∃ v ∈ B, A.signal univ v i ≠ 0 := by
  simp only [supportOf,mem_biUnion,mem_nz]

theorem supportOf_insert (B : Finset V) (v : V) :
    (A.supportOf (insert v B)).card ≤
      nnz (A.external v) + (A.supportOf (B ∪ A.parents univ v)).card := by
  classical
  have sub : A.supportOf (insert v B) ⊆ nz (A.external v) ∪ A.supportOf (B ∪ A.parents univ v) := by
    intro i hi
    obtain ⟨u,hu,hne⟩ := (A.mem_supportOf).mp hi
    rcases mem_insert.mp hu with rfl | hb
    · by_cases he : A.external u i = 0
      · rw [A.signal_eq,he,zero_add] at hne
        obtain ⟨w,hw,ne⟩ := exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨hw₁,hw₂⟩ := ne_zero_and_ne_zero_of_mul ne
        exact mem_union_right _ (A.mem_supportOf.mpr
          ⟨w,mem_union_right _ (mem_filter.mpr ⟨hw,hw₁⟩),hw₂⟩)
      · exact mem_union_left _ ((mem_nz ..).mpr he)
    · exact mem_union_right _ (A.mem_supportOf.mpr ⟨u,mem_union_left _ hb,hne⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem support_expansion (W : Finset V)
    (hw : ∀ v ∈ W, ∀ u ∈ A.parents univ v, u ∈ W)
    (B : Finset V) (hb : B ⊆ W) :
    (A.supportOf B).card ≤ B.card + ∑ u ∈ W, A.excess u := by
  induction W using Finset.strongInductionOn generalizing B with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with h|h
    · subst W
      have := subset_empty.mp hb
      simp [this,supportOf]
    obtain ⟨v,hv,hm⟩ := exists_max_image W A.level h
    have he (b) (hwb : b ∈ W) (u) (hu : u ∈ A.parents univ b) : u ∈ W.erase v := by
      have lt := (A.earlier b u (mem_filter.mp hu).2).trans_le (hm b hwb)
      exact mem_erase.mpr ⟨fun e => lt.ne (congrArg A.level e),hw _ hwb _ hu⟩
    have prev := ih (W.erase v) (erase_ssubset hv)
      (fun w h => he _ (mem_erase.mp h).2)
    rw [← add_sum_erase W _ hv]
    by_cases h : v ∈ B
    · have sub : B.erase v ∪ A.parents univ v ⊆ W.erase v :=
        union_subset (erase_subset_erase v hb) (he v hv)
      have h1 := prev _ sub
      have h2 := A.supportOf_insert (B.erase v) v
      rw [insert_erase h] at h2
      have h3 := card_union_le (B.erase v) (A.parents univ v)
      have h4 := card_erase_add_one h
      unfold excess degree
      unfold excess degree at h1
      omega
    · have h1 := prev B (fun w hw => mem_erase.mpr ⟨by rintro rfl; contradiction,hb hw⟩)
      omega

theorem first_generator {L : ℕ} (h : (A.generators L).Nonempty) :
    L + (A.generators L).card ≤ (∑ v, A.excess v) + 2 := by
  obtain ⟨v,hv,hm⟩ := exists_min_image _ A.level h
  let W := insert v (univ.filter fun u => A.level u < A.level v)
  have closed (w) (hw : w ∈ W) (u) (hu : u ∈ A.parents univ w) : u ∈ W := by
    have hw' : A.level w ≤ A.level v := by
      rcases mem_insert.mp hw with rfl|h'
      · exact le_rfl
      · exact (mem_filter.mp h').2.le
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_univ _,(A.earlier w u (mem_filter.mp hu).2).trans_le hw'⟩)
  have h1 := A.support_expansion W closed {v} (singleton_subset_iff.mpr (mem_insert_self _ _))
  rw [card_singleton] at h1
  have hs : A.supportOf {v} = nz (A.signal univ v) := by
    ext i
    simp [A.mem_supportOf,mem_nz]
  rw [hs] at h1
  have l : L ≤ (nz (A.signal univ v)).card := (mem_filter.mp hv).2.1
  let D := (A.generators L).erase v
  have dj : Disjoint W D := by
    apply disjoint_left.mpr
    intro u hu hd
    obtain ⟨ne,he⟩ := mem_erase.mp hd
    exact (mem_filter.mp ((mem_insert.mp hu).resolve_left ne)).2.not_ge (hm _ he)
  have h2 : (∑ u ∈ W, A.excess u) + ∑ u ∈ D, A.excess u ≤ ∑ u, A.excess u := by
    rw [← sum_union dj]
    exact sum_le_sum_of_subset (subset_univ _)
  have h3 : D.card ≤ ∑ u ∈ D, A.excess u := by
    calc
      D.card = ∑ _ ∈ D, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        have : 2 ≤ A.degree univ w := (mem_filter.mp (mem_erase.mp hw).2).2.2
        unfold excess
        omega
  have h4 : D.card + 1 = (A.generators L).card := card_erase_add_one hv
  omega

omit [DecidableEq V] in
theorem is_multiple (L : ℕ) (hL : 2 ≤ L) (v : V) (h : L ≤ nnz (A.signal univ v)) :
    ∃ u ∈ A.generators L, ∃ c : K, A.signal univ v = c • A.signal univ u := by
  classical
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : 2 ≤ A.degree univ v
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,h,hv⟩,1,(one_smul _ _).symm⟩
    have ht := A.nnz_step univ v
    unfold degree at hv
    have hp : (A.parents univ v).card = 1 := by
      by_contra ne
      rw [card_eq_zero.mp (show (A.parents univ v).card = 0 by omega),sum_empty] at ht
      omega
    have he : nnz (A.external v) = 0 := by omega
    obtain ⟨w,hw⟩ := card_eq_one.mp hp
    rw [hw,sum_singleton,he,zero_add] at ht
    have hew : A.edge v w ≠ 0 := (mem_filter.mp
      (show w ∈ A.parents univ v from hw.symm ▸ mem_singleton_self w)).2
    obtain ⟨u,hu,c,hc⟩ := ih _ (hn ▸ A.earlier v w hew) w (h.trans ht) rfl
    refine ⟨u,hu,A.edge v w * c,?_⟩
    rw [mul_smul,← hc]
    ext i
    have h0 : A.external v i = 0 := by
      by_contra he'
      have := card_pos.mpr (show (nz (A.external v)).Nonempty from
        ⟨i,(mem_nz ..).mpr he'⟩)
      exact this.ne' he
    rw [A.signal_eq,h0,zero_add,sum_eq_single w]
    · rfl
    · intro z hz hne
      have h0' : A.edge v z = 0 := by
        by_contra ne
        have : z ∈ A.parents univ v := mem_filter.mpr ⟨hz,ne⟩
        rwa [hw,mem_singleton,iff_false_intro hne] at this
      rw [h0',zero_mul]
    · simp

end FourierEndpoint.WireNetwork.Side
