import WireSeparated

open Finset

namespace FourierEndpoint.WireNetwork.Side

variable {K I V : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V] (A : Side K I V)

def overhead (v : V) : ℕ :=
  A.degree univ v - if nnz (A.external v) = 0 then 0 else 1

def extra (L : ℕ) : Finset V :=
  (A.generators L).filter fun v => 2 ≤ A.overhead v

theorem excess_le_overhead (v : V) : A.excess v ≤ A.overhead v := by
  unfold excess overhead
  split <;> omega

theorem overhead_count :
    ∑ v, A.degree univ v =
      (univ.filter fun v => nnz (A.external v) ≠ 0).card + ∑ v, A.overhead v := by
  rw [card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold overhead degree
  split_ifs <;> omega

theorem double_charge {L : ℕ} (h : (A.generators L).Nonempty) :
    L + (A.generators L).card + (A.extra L).card ≤ (∑ u, A.overhead u) + 3 := by
  classical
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
  have hs : A.supportOf {v} = nz (A.signal univ v) := by
    ext i
    simp [A.mem_supportOf,mem_nz]
  rw [card_singleton,hs] at h1
  have l : L ≤ (nz (A.signal univ v)).card := (mem_filter.mp hv).2.1
  let D := (A.generators L).erase v
  have dj : Disjoint W D := by
    apply disjoint_left.mpr
    intro u hu hd
    obtain ⟨ne,he⟩ := mem_erase.mp hd
    exact (mem_filter.mp ((mem_insert.mp hu).resolve_left ne)).2.not_ge (hm _ he)
  have h2 : (∑ u ∈ W, A.excess u) + ∑ u ∈ D, A.overhead u ≤ ∑ u, A.overhead u := by
    refine (Nat.add_le_add_right (sum_le_sum (fun u _ => A.excess_le_overhead u)) _).trans ?_
    rw [← sum_union dj]
    exact sum_le_sum_of_subset (subset_univ _)
  have h3 : D.card + (D.filter fun u => 2 ≤ A.overhead u).card ≤ ∑ u ∈ D, A.overhead u := by
    rw [card_filter, show D.card = ∑ _ ∈ D, 1 by simp, ← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    have hdeg := (mem_filter.mp (mem_erase.mp hu).2).2.2
    have h1 := A.excess_le_overhead u
    unfold excess at h1
    split <;> omega
  have h4 : D.card + 1 = (A.generators L).card := card_erase_add_one hv
  have h5 : (A.extra L).card ≤ (D.filter fun u => 2 ≤ A.overhead u).card + 1 := by
    have hi : A.extra L ⊆ insert v (D.filter fun u => 2 ≤ A.overhead u) := by
      intro u hu
      obtain ⟨hg,he⟩ := mem_filter.mp hu
      by_cases h : u = v
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨h,hg⟩,he⟩)
    exact (card_le_card hi).trans (card_insert_le ..)
  omega

end FourierEndpoint.WireNetwork.Side
