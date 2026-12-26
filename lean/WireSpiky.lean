import WireSupport
import Mathlib.Data.Fintype.EquivFin

open Finset

namespace FourierEndpoint.WireNetwork

variable {K X Y J : Type} [Field K] [DecidableEq K] [Fintype J] {t u : ℕ}

private theorem sparse_list (r : J → K) (h : nnz r ≤ t) :
    ∃ (s : Fin t → Option J) (a : Fin t → K),
      ∀ f : Option J → K, ∑ j, r j * f (some j) = ∑ i, a i * f (s i) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (nz r) ≤ Fintype.card (Fin t) by simpa [nnz] using h)
  let s := Function.extend e (fun x => some (x.val : J)) (fun _ => none)
  let a := Function.extend e (fun x => r x.val) (fun _ => 0)
  refine ⟨s,a,fun f => ?_⟩
  calc
    _ = ∑ x : nz r, r x.val * f (some x.val) := by
      symm
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
      intro j hj
      have h0 : r j = 0 := by
        by_contra hn
        exact hj ⟨⟨j,(mem_nz r j).mpr hn⟩, rfl⟩
      rw [h0,zero_mul]
    _ = _ := by
      refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
      · intro i hi
        simp only [a,Function.extend_apply' _ _ i hi,zero_mul]
      · intro x
        simp only [s,a,e.injective.extend_apply]

theorem spiky_decomposition [DecidableEq J]
    (Q : Matrix X J K) (A : Matrix J Y K)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ∃ (s : X → Fin t → Option J) (r : Y → Fin u → Option J)
      (a : X → Fin t → K) (b : Y → Fin u → K), ∀ x y,
      (Q * A) x y = ∑ i, ∑ j, if s x i = r y j then a x i * b y j else 0 := by
  classical
  choose s a ha using fun x => sparse_list (Q x) (ht x)
  choose r b hb using fun y => sparse_list (A.transpose y) (hu y)
  refine ⟨s,r,a,b,fun x y => ?_⟩
  let v (z : Option J) := ∑ j, if z = r y j then b y j else 0
  have hv (k : J) : v (some k) = A k y := by
    have h := hb y (fun z => if some k = z then 1 else 0)
    simpa [v,mul_ite] using h.symm
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, Q x k * v (some k) := by simp only [hv]
    _ = _ := by
      rw [ha x v]
      simp only [v,mul_sum,mul_ite,mul_zero]

end FourierEndpoint.WireNetwork
