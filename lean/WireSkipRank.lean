import WireMarkedFactor
import WireSplitTransfer
import WireTagSupport

open Finset

namespace FourierEndpoint.WireNetwork.Net

open Marked

variable {K I O V : Type} {d : ℕ} [Field K] (G : Net K I O V d)

def skipMatrix (U : Finset V) (h : Fin (d-1)) :
    Matrix (O ⊕ ↥(U.filter fun v => h < G.tagIndex v))
      (I ⊕ ↥(U.filter fun v => G.tagIndex v < h)) K
  | .inl o, .inl i => G.direct o i
  | .inl o, .inr a => G.sink o a.val
  | .inr b, .inl i => G.forward.external b.val i
  | .inr b, .inr a => G.forward.edge b.val a.val

variable [DecidableEq K] [Fintype O] [Fintype I] [DecidableEq V]

omit [DecidableEq K] in
private theorem tag_unit {t : Tag d} (h : Fin (d-1))
    (ht : (1 : MonoidAlgebra K (Tag d)).coeff t ≠ 0) : t h = 1 := by
  have e : t = 1 :=
    (tag_single (s:=1) (r:=(1:K)) (Finsupp.mem_support_iff.mpr ht)).1
  rw [e]; rfl

theorem skip_rank_expansion (U : Finset V) (h : Fin (d-1)) :
    ∃ x : Fin (G.skipMatrix U h).rank → O → MonoidAlgebra K (Tag d),
    ∃ y : Fin (G.skipMatrix U h).rank → I → MonoidAlgebra K (Tag d),
      (G.withTags U).transfer (U.filter fun v => G.tagIndex v ≠ h) =
        ∑ l, Matrix.vecMulVec (x l) (y l) ∧
      (∀ l o t, (x l o).coeff t ≠ 0 → t h = 1) ∧
      (∀ l i t, (y l i).coeff t ≠ 0 → t h = 1) := by
  classical
  let A := U.filter fun v => G.tagIndex v < h
  let B := U.filter fun v => h < G.tagIndex v
  have disj : Disjoint A B := by
    exact disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.not_ge (mem_filter.mp hb).2.le
  have filt : U.filter (fun v => G.tagIndex v ≠ h) = A ∪ B := by
    ext v
    simp only [A,B,mem_filter,mem_union,ne_eq,← and_or_left]
    exact and_congr_right' ne_iff_lt_or_gt
  have avoid (v : V) (hv : v ∈ A ∪ B) : h ≠ G.tagIndex v := by
    rw [← filt] at hv
    exact (mem_filter.mp hv).2.symm
  let C := G.withTags U
  let X : O ⊕ ↥B → O → MonoidAlgebra K (Tag d) :=
    Sum.elim (fun o' o => if o'=o then 1 else 0) (fun b => C.backward.signal B b.val)
  let Y : I ⊕ ↥A → I → MonoidAlgebra K (Tag d) :=
    Sum.elim (fun i' i => if i'=i then 1 else 0) (fun a i =>
      MonoidAlgebra.single (G.outTag U a.val) 1 * C.forward.signal (A ∪ B) a.val i)
  rw [filt]
  refine rank_through h _ (G.skipMatrix U h) X Y ?_ ?_ ?_
  · rintro (o'|b) o t ht
    · by_cases he : o'=o
      · exact tag_unit h (by simpa [X,he] using ht)
      · simp [X,he] at ht
    · have ne := avoid _ (mem_union_right A b.property)
      exact (G.backward_tag U B b.val o (Finsupp.mem_support_iff.mpr ht) h
        (fun v hv _ => avoid _ (mem_union_right A hv))).trans (G.outTag_other U b.val ne)
  · rintro (i'|a) i t ht
    · by_cases he : i'=i
      · exact tag_unit h (by simpa [Y,he] using ht)
      · simp [Y,he] at ht
    · change (MonoidAlgebra.single (G.outTag U a.val) (1:K) *
        C.forward.signal (A ∪ B) a.val i).coeff t ≠ 0 at ht
      obtain ⟨_,q,hq,rfl⟩ := tag_shift (Finsupp.mem_support_iff.mpr ht)
      have ne := avoid _ (mem_union_left B a.property)
      rw [Pi.mul_apply, G.outTag_other U a.val ne,
        G.forward_tag U _ a.val i hq h (fun v hv _ => avoid _ hv), one_mul]
  · intro o i
    rw [C.transfer_disjoint_union A B disj o i]
    simp only [Fintype.sum_sum_type,X,Y,Sum.elim_inl,Sum.elim_inr,skipMatrix,
      ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,sum_ite_eq',mem_univ,
      ite_true,← mul_assoc,MonoidAlgebra.single_mul_single]
    rw [sum_subtype A (p:=fun v => v ∈ A) (fun _ => Iff.rfl),
      sum_subtype B (p:=fun v => v ∈ B) (fun _ => Iff.rfl)]
    refine congrArg₂ (· + ·) rfl ?_
    apply sum_congr rfl
    intro b _
    rw [sum_subtype A (p:=fun v => v ∈ A) (fun _ => Iff.rfl)]
    rfl

end FourierEndpoint.WireNetwork.Net
