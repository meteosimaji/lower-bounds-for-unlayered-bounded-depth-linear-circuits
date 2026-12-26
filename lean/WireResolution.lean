import WireBranchMass
import WireSkipRank
import Mathlib.Data.Finset.Sum

open Finset

namespace FourierEndpoint.WireNetwork

namespace Marked

variable {K I O : Type} {d : ℕ} [Field K]

def NeutralExpansion (M : Matrix O I (MonoidAlgebra K (Tag d)))
    (h : Fin (d-1)) (r : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (x : J → O → MonoidAlgebra K (Tag d))
      (y : J → I → MonoidAlgebra K (Tag d)),
    Fintype.card J = r ∧ M = ∑ l, Matrix.vecMulVec (x l) (y l) ∧
      (∀ l o t, (x l o).coeff t ≠ 0 → t h = 1) ∧
      (∀ l i t, (y l i).coeff t ≠ 0 → t h = 1)

theorem NeutralExpansion.min {M : Matrix O I (MonoidAlgebra K (Tag d))}
    {h : Fin (d-1)} {a b : ℕ} (ha : NeutralExpansion M h a)
    (hb : NeutralExpansion M h b) : NeutralExpansion M h (min a b) := by
  rcases le_total a b with ab | ba
  · rwa [min_eq_left ab]
  · rwa [min_eq_right ba]

theorem neutral_expansion [Fintype I] [Fintype O]
    (M : Matrix O I (MonoidAlgebra K (Tag d))) (h : Fin (d-1))
    (hm : ∀ o i t, (M o i).coeff t ≠ 0 → t h = 1) :
    NeutralExpansion M h (min (Fintype.card I) (Fintype.card O)) := by
  classical
  have unit (t : Tag d) (e : (1 : MonoidAlgebra K (Tag d)).coeff t ≠ 0) : t h = 1 := by
    have he : t = 1 :=
      (tag_single (s:=1) (r:=(1:K)) (Finsupp.mem_support_iff.mpr e)).1
    rw [he]; rfl
  apply NeutralExpansion.min
  · refine ⟨I,inferInstance,fun i o => M o i,fun i j => if i=j then 1 else 0,
      rfl,?_,(fun i o => hm o i),?_⟩
    · ext o i
      simp [Matrix.sum_apply,Matrix.vecMulVec_apply]
    intro i j t he
    dsimp only at he
    split at he
    · exact unit t he
    · simp at he
  · refine ⟨O,inferInstance,fun o p => if o=p then 1 else 0,fun o => M o,
      rfl,?_,?_,hm⟩
    · ext o i
      simp [Matrix.sum_apply,Matrix.vecMulVec_apply]
    intro o p t he
    dsimp only at he
    split at he
    · exact unit t he
    · simp at he

end Marked

namespace Net

open Marked

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (G : Net K I O V d)

omit [DecidableEq K] in
noncomputable def skipCost (U : Finset V) (h : Fin (d-1)) : ℕ :=
  min (min (Fintype.card I) (Fintype.card O)) (G.skipMatrix U h).rank

variable [DecidableEq V]

theorem skip_expansion (U : Finset V) (h : Fin (d-1)) :
    NeutralExpansion ((G.withTags U).transfer (U.filter fun v => G.tagIndex v ≠ h))
      h (G.skipCost U h) := by
  apply NeutralExpansion.min
  · apply neutral_expansion
    intro o i t ht
    exact G.transfer_tag U _ o i (Finsupp.mem_support_iff.mpr ht) h
      fun _ hv => (mem_filter.mp hv).2.symm
  obtain ⟨x,y,hm,hx,hy⟩ := G.skip_rank_expansion U h
  exact ⟨_,inferInstance,x,y,Fintype.card_fin _,hm,hx,hy⟩

theorem level_resolution (U : Finset V) (h : Fin (d-1)) :
    Resolves.{0,0,0,0}
      (fun t : ↥(tags ((G.withTags U).transfer U)) => t.val)
      (fun t => coeff ((G.withTags U).transfer U) t.val) h
      (G.outWires U h + G.skipCost U h) := by
  let C := G.withTags U
  let A := U.filter (fun v => G.tagIndex v = h)
  let W := U.filter (fun v => G.tagIndex v ≠ h)
  obtain ⟨J,inst,x,y,card,he,hx,hy⟩ := G.skip_expansion U h
  let g : V ⊕ J → ℕ := Sum.elim (G.backward.degree U) (fun _ => 1)
  let X := Sum.elim (C.backward.signal U) x
  let Y := Sum.elim (C.forward.signal W) y
  apply resolves_of_vecMulVec _ (A.disjSum (univ : Finset J)) g X Y
  · rw [sum_disjSum]
    simp only [X,Y,Sum.elim_inl,Sum.elim_inr,← he]
    exact C.transfer_filter U (fun v => G.tagIndex v = h)
  · rintro (v|j) hv o t ht
    · have eq := (mem_filter.mp (inl_mem_disjSum.mp hv)).2
      rw [← eq]
      exact (G.backward_tag U U v o (Finsupp.mem_support_iff.mpr ht)
        _ (fun _ _ lt => lt.ne)).trans (G.outTag_at U v)
    · exact hx j o t ht
  · rintro (v|j) hv i t ht
    · have eq := (mem_filter.mp (inl_mem_disjSum.mp hv)).2
      rw [← eq]
      exact G.forward_tag U W v i (Finsupp.mem_support_iff.mpr ht)
        _ (fun _ _ lt => lt.ne')
    · exact hy j i t ht
  · rw [sum_disjSum]
    simp only [g,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,smul_eq_mul,
      mul_one,card]
    exact le_rfl

end Net

end FourierEndpoint.WireNetwork
