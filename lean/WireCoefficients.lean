import WireMarked
import Mathlib.Algebra.MonoidAlgebra.Basic

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O : Type} [Field K] {d : ℕ}

noncomputable def augment (K : Type) [Field K] (d : ℕ) : MonoidAlgebra K (Tag d) →+* K :=
  (MonoidAlgebra.lift K K (Tag d) 1).toRingHom

theorem augment_single (t : Tag d) (v : K) :
    augment K d (MonoidAlgebra.single t v) = v := by
  simp [augment,MonoidAlgebra.lift_single]

theorem augment_apply (p : MonoidAlgebra K (Tag d)) :
    augment K d p = ∑ t ∈ p.coeff.support, p.coeff t := by
  simp [augment,MonoidAlgebra.lift_apply,Finsupp.sum]

def coeff (M : Matrix O I (MonoidAlgebra K (Tag d))) (t : Tag d) : Matrix O I K :=
  M.map (fun p => p.coeff t)

theorem coeff_apply (M : Matrix O I (MonoidAlgebra K (Tag d))) (t : Tag d) (o : O) (i : I) :
    coeff M t o i = (M o i).coeff t := rfl

variable [Fintype O] [Fintype I]

def tags (M : Matrix O I (MonoidAlgebra K (Tag d))) : Finset (Tag d) :=
  univ.biUnion fun o => univ.biUnion fun i => (M o i).coeff.support

theorem support_subset_tags (M : Matrix O I (MonoidAlgebra K (Tag d))) (o : O) (i : I) :
    (M o i).coeff.support ⊆ tags M := by
  intro t ht
  exact mem_biUnion.mpr ⟨o,mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,ht⟩⟩

theorem mem_tags (M : Matrix O I (MonoidAlgebra K (Tag d))) (t : Tag d) :
    t ∈ tags M ↔ ∃ o i, (M o i).coeff t ≠ 0 := by
  simp [tags,Finsupp.mem_support_iff]

theorem coeff_sum (M : Matrix O I (MonoidAlgebra K (Tag d))) :
    (∑ t : ↥(tags M), coeff M t.val) = M.map (augment K d) := by
  rw [univ_eq_attach, sum_attach (tags M) (coeff M)]
  ext o i
  rw [Matrix.sum_apply,Matrix.map_apply,augment_apply]
  simp only [coeff_apply]
  exact (sum_subset (support_subset_tags M o i) fun _ _ h => Finsupp.notMem_support_iff.mp h).symm

theorem piece_coeff (M : Matrix O I (MonoidAlgebra K (Tag d))) (t : Tag d) :
    piece (fun s : ↥(tags M) => s.val) (fun s => coeff M s.val) t = coeff M t := by
  rw [piece,univ_eq_attach,sum_attach (tags M) (fun s => if s = t then coeff M s else 0),
    sum_ite_eq' (tags M) t (coeff M)]
  split
  · rfl
  · rename_i h
    ext o i
    exact (Finsupp.notMem_support_iff.mp (fun ht => h (support_subset_tags M o i ht))).symm

private def forceTag (h : Fin (d-1)) (g : ℕ) (t : Tag d) : Tag d :=
  if t h = g then t else fun _ => g

private theorem forceTag_at (h : Fin (d-1)) (g : ℕ) (t : Tag d) :
    forceTag h g t h = g := by
  unfold forceTag
  split
  · assumption
  · rfl

private theorem tagged_product (x y : MonoidAlgebra K (Tag d)) (h : Fin (d-1)) (g : ℕ)
    (hx : ∀ t, x.coeff t ≠ 0 → t h = g) (hy : ∀ t, y.coeff t ≠ 0 → t h = 1)
    {L R : Finset (Tag d)} (hl : x.coeff.support ⊆ L) (hr : y.coeff.support ⊆ R) (t : Tag d) :
    (x*y).coeff t = ∑ l : ↥L, ∑ r : ↥R,
      if forceTag h g l.val * forceTag h 1 r.val = t then
        x.coeff l.val * y.coeff r.val else 0 := by
  rw [MonoidAlgebra.coeff_mul, x.coeff.sum_of_support_subset hl _ (by
    intro l _
    simp [Finsupp.sum])]
  rw [sum_subtype L (p := fun t => t ∈ L) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro l _
  rw [y.coeff.sum_of_support_subset hr _ (by intro r _; simp)]
  rw [sum_subtype R (p := fun t => t ∈ R) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro r _
  by_cases a : x.coeff l.val = 0
  · simp [a]
  by_cases b : y.coeff r.val = 0
  · simp [b]
  simp only [forceTag,hx _ a,hy _ b,ite_true]

theorem resolves_of_vecMulVec (M : Matrix O I (MonoidAlgebra K (Tag d)))
    {β : Type} (J : Finset β) (g : β → ℕ)
    (x : β → O → MonoidAlgebra K (Tag d)) (y : β → I → MonoidAlgebra K (Tag d))
    {h : Fin (d-1)} {c : ℕ}
    (hm : M = ∑ j ∈ J, Matrix.vecMulVec (x j) (y j))
    (hx : ∀ j ∈ J, ∀ o t, (x j o).coeff t ≠ 0 → t h = g j)
    (hy : ∀ j ∈ J, ∀ i t, (y j i).coeff t ≠ 0 → t h = 1)
    (hc : (∑ j ∈ J, g j) ≤ c) :
    Resolves.{0,0,0,0} (fun t : ↥(tags M) => t.val) (fun t => coeff M t.val) h c := by
  let L := J.biUnion fun j => univ.biUnion fun o => (x j o).coeff.support
  let R := J.biUnion fun j => univ.biUnion fun i => (y j i).coeff.support
  refine ⟨↥J,↥L,↥R,inferInstance,inferInstance,inferInstance,fun j => g j.val,
    fun j l => forceTag h (g j.val) l.val,fun _ r => forceTag h 1 r.val,
    fun j l o => (x j.val o).coeff l.val,fun j r i => (y j.val i).coeff r.val,?_,?_,?_⟩
  · rwa [univ_eq_attach,sum_attach J g]
  · intro j l r
    simp only [Pi.mul_apply,forceTag_at,forceTag_at,mul_one]
  · intro t
    rw [piece_coeff,hm]
    ext o i
    simp only [coeff_apply,Matrix.sum_apply,Matrix.ite_apply,Matrix.vecMulVec_apply,
      MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Matrix.zero_apply]
    rw [sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro j _
    apply tagged_product _ _ h (g j.val) (hx _ j.property o) (hy _ j.property i)
    · exact fun _ he => mem_biUnion.mpr ⟨j.val,j.property,mem_biUnion.mpr ⟨o,mem_univ _,he⟩⟩
    · exact fun _ he => mem_biUnion.mpr ⟨j.val,j.property,mem_biUnion.mpr ⟨i,mem_univ _,he⟩⟩

end FourierEndpoint.WireNetwork.Marked
