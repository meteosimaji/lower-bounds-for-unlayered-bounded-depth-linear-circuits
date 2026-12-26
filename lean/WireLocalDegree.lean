import WireLocalEmbed
import WireSubsetAny
import WireSupportLift

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open PartialMatch Spectral

variable {n i j r s a t u : ℕ} {K X Y J : Type} [Field K]

def HasBlock (a : ℕ) (M : Matrix X Y K) : Prop :=
  ∃ (f : Bits a ↪ X) (g : Bits a ↪ Y), M.submatrix f g = disjointnessMatrix a K

theorem match_hasBlock (K : Type) [Field K] (hs : s ≤ i) (hr : r+i ≤ n) :
    HasBlock (matchSize n i r s) (matchBlock n i r s K) := by
  obtain ⟨f,g,h⟩ := match_local hs hr
  refine ⟨f,g,?_⟩
  ext x y
  simp only [Matrix.submatrix_apply, matchBlock, Matrix.of_apply, disjointnessMatrix,
    h, Orthogonal]

theorem disjoint_hasBlock (K : Type) [Field K] (hs : i+j ≤ n) :
    HasBlock (disjointSize n i j) (disjointBlock n i j K) := by
  obtain ⟨f,g,h⟩ := disjoint_local hs
  refine ⟨f,g,?_⟩
  ext x y
  unfold Avoids at h
  simp only [Matrix.submatrix_apply, disjointBlock, Matrix.of_apply, disjointnessMatrix,
    h, Orthogonal]

variable [DecidableEq K] [Fintype J]

theorem HasBlock.degree_product {M : Matrix X Y K} (h : HasBlock a M)
    {Q : Matrix X J K} {A : Matrix J Y K} (hm : Q*A = M)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤ (u:ℝ)*t := by
  obtain ⟨f,g,hfg⟩ := h
  have he : Q.submatrix f id * A.submatrix id g = disjointnessMatrix a K := by
    rw [← hfg,← hm]
    rfl
  exact disjointness_degree_product_all he (fun x => ht (f x)) (fun y => hu (g y))

theorem match_degree_product (hs : s ≤ i) (hr : r+i ≤ n)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Pattern n r s) K}
    (hm : Q*A = matchBlock n i r s K)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ((2:ℝ)^matchSize n i r s)^((Real.sqrt 5 - 2)/2) ≤ (u:ℝ)*t :=
  (match_hasBlock K hs hr).degree_product hm ht hu

theorem disjoint_degree_product (hs : i+j ≤ n)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Slice n j) K}
    (hm : Q*A = disjointBlock n i j K)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ((2:ℝ)^disjointSize n i j)^((Real.sqrt 5 - 2)/2) ≤ (u:ℝ)*t :=
  (disjoint_hasBlock K hs).degree_product hm ht hu

variable {p m : ℕ} [ExpChar K p] [Fintype K]

theorem HasBlock.support_degree {M : Matrix X Y K} (h : HasBlock a M)
    (hp : 1 ≤ p) (hc : Fintype.card K = p^m)
    {Q : Matrix X J K} {A : Matrix J Y K}
    (hm : ∀ x y, (if (Q*A) x y = 0 then 0 else 1) = M x y)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤ ((u:ℝ)*t)^(m*(p-1)) := by
  obtain ⟨L,R,hg,hl,hr⟩ := SupportLift.from_support hp hc hm ht hu
  simpa only [Nat.cast_pow,mul_pow] using h.degree_product hg hl hr

theorem match_support_degree (hs : s ≤ i) (hr : r+i ≤ n)
    (hp : 1 ≤ p) (hc : Fintype.card K = p^m)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Pattern n r s) K}
    (hm : ∀ x y, (if (Q*A) x y = 0 then 0 else 1) = matchBlock n i r s K x y)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ((2:ℝ)^matchSize n i r s)^((Real.sqrt 5 - 2)/2) ≤ ((u:ℝ)*t)^(m*(p-1)) :=
  (match_hasBlock K hs hr).support_degree hp hc hm ht hu

theorem disjoint_support_degree (hs : i+j ≤ n)
    (hp : 1 ≤ p) (hc : Fintype.card K = p^m)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Slice n j) K}
    (hm : ∀ x y, (if (Q*A) x y = 0 then 0 else 1) = disjointBlock n i j K x y)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ((2:ℝ)^disjointSize n i j)^((Real.sqrt 5 - 2)/2) ≤ ((u:ℝ)*t)^(m*(p-1)) :=
  (disjoint_hasBlock K hs).support_degree hp hc hm ht hu

end FourierEndpoint.WireNetwork.LocalBlock
