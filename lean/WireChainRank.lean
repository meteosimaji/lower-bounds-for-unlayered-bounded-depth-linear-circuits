import WireChains

open Finset

namespace FourierEndpoint.WireNetwork.Chains

theorem rank_of_row_cover {Y X D K : Type} [Fintype Y] [Fintype X] [Field K]
    (A : Matrix Y X K) (f : Y → D) (hf : Function.Injective f) (B : Finset D)
    (h : ∀ y x, A y x ≠ 0 → f y ∈ B) :
    A.rank ≤ B.card := by
  classical
  let J := univ.filter fun y => f y ∈ B
  have hc : J.card ≤ B.card :=
    card_le_card_of_injOn f (fun _ hy => (mem_filter.mp hy).2) hf.injOn
  let g : ↥J → X → K := fun y => A.row y.val
  have sub : Submodule.span K (Set.range A.row) ≤ Submodule.span K (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    by_cases hy : f y ∈ B
    · exact Submodule.subset_span ⟨⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,rfl⟩
    · have zero : A.row y = 0 := by
        funext x
        exact not_ne_iff.mp fun hn => hy (h y x hn)
      rw [zero]
      exact Submodule.zero_mem _
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans
    ((finrank_range_le_card (R:=K) g).trans ((Fintype.card_coe J).le.trans hc))

variable {r d : ℕ} {I O : Type} (ρ : Fin (d-1) → ℕ) (a : Fin r ↪ O)

open scoped Classical

theorem dest_cover (h : Fin (d-1)) (j : Fin r) (t : ℕ)
    (lt : t < h.val + 1) (gt : h.val + 1 < successor ρ j t) :
    dest ρ a j t ∈ (univ.filter fun k : Fin r => k.val < ρ h).image
      (fun k => dest ρ a k (h.val + 1)) := by
  have hs := successor_skip ρ j h lt gt
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hs.1⟩,(dest_congr ρ a j hs.2).symm⟩

variable (K : Type) [Field K] (b : Fin r ↪ I) (hd : 0 < d)

theorem rank_le [Fintype I] [Fintype O] (h : Fin (d-1)) :
    ((circuit ρ a K b hd).skipMatrix univ h).rank ≤ ρ h := by
  let C := circuit ρ a K b hd
  let F := univ.filter fun v => h < C.tagIndex v
  let f : O ⊕ ↥F → O ⊕ Vertex r ρ := Sum.map id Subtype.val
  have hf : Function.Injective f := by
    rintro (o|v) (p|w) he
    · exact congrArg Sum.inl (Sum.inl.inj he)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
  let B := (univ.filter fun k : Fin r => k.val < ρ h).image
      (fun k => dest ρ a k (h.val + 1))
  have hb : B.card ≤ ρ h := card_image_le.trans
    (Fin.card_filter_val_lt.le.trans (min_le_right _ _))
  have hm : h.val + 1 < d := by omega
  refine (rank_of_row_cover _ f hf B ?_).trans hb
  rintro (o|v) (i|u) hn
  · obtain ⟨j,_,he⟩ := input_ne ρ a K b (q:=.inl o) (i:=i) hn
    change Sum.inl o ∈ B
    rw [← he]
    exact dest_cover ρ a h j 0 (Nat.succ_pos _) ((dest_last ρ a j hd he).2.symm ▸ hm)
  · have he := link_ne ρ a K (q:=.inl o) (v:=u.val) hn
    have lo : level ρ u.val < h.val + 1 := Nat.succ_lt_succ (mem_filter.mp u.property).2
    change Sum.inl o ∈ B
    rw [← he]
    apply dest_cover ρ a h _ _ lo
    rwa [(dest_last ρ a _ (below ρ _) he).2]
  · obtain ⟨j,_,he⟩ := input_ne ρ a K b (q:=.inr v.val) (i:=i) hn
    have hi : h.val + 1 < level ρ v.val := Nat.succ_lt_succ (mem_filter.mp v.property).2
    change Sum.inr v.val ∈ B
    rw [← he]
    apply dest_cover ρ a h j 0 (Nat.succ_pos _)
    rwa [(dest_step ρ a _ he).2]
  · have he := link_ne ρ a K (q:=.inr v.val) (v:=u.val) hn
    have lo : level ρ u.val < h.val + 1 := Nat.succ_lt_succ (mem_filter.mp u.property).2
    have hi : h.val + 1 < level ρ v.val := Nat.succ_lt_succ (mem_filter.mp v.property).2
    change Sum.inr v.val ∈ B
    rw [← he]
    apply dest_cover ρ a h _ _ lo
    rwa [(dest_step ρ a _ he).2]

end FourierEndpoint.WireNetwork.Chains
