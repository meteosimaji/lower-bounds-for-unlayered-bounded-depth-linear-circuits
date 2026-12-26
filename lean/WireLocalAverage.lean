import WireLocalCross

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open Spectral PartialMatch Marked

variable {K J X Y G : Type} [Field K] [DecidableEq K] [Fintype J]
    [Fintype X] [Fintype Y] [Group G] [Fintype G] {a n i j r s : ℕ}

private theorem excess (N x y : ℝ) (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (N^exponent 3)^3 ≤ N * y^2 * (N*x)^2) :
    N ^ ((Real.sqrt 5 - 2) / 2) ≤ x*y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < N ^ 3)
  calc
    _ = (N^exponent 3)^3 := by
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_natCast,
        ← Real.rpow_add hN]
      congr 1
      norm_num [exponent]
      ring
    _ ≤ _ := h
    _ = _ := by ring

theorem HasBlock.mean_product {M : Matrix X Y K} (h : HasBlock a M)
    (L : Orbit G X) (R : Orbit G Y) (hi : ∀ g x y, M (L.perm g x) (R.perm g y) = M x y)
    {Q : Matrix X J K} {A : Matrix J Y K} (hm : Q*A = M) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤ mean Q * mean A.transpose := by
  obtain ⟨f,g,hfg⟩ := h
  let U (p : G) := Q.submatrix (L.perm p ∘ f) id
  let V (p : G) := A.submatrix id (R.perm p ∘ g)
  have exact_restriction (p : G) : U p * V p = disjointnessMatrix a K := by
    rw [← hfg]
    ext x y
    change (Q*A) (L.perm p (f x)) (R.perm p (g y)) = M (f x) (g y)
    rw [hm,hi]
  have bound := averaged_cube (by positivity : (0:ℝ) < (((2:ℝ)^a)^exponent 3)^3)
    (fun p => (entries (U p) : ℝ)) (fun p y => (nnz ((V p).transpose y) : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (L.sum_entries Q f) (fun y => R.sum_row A.transpose (g y))
    (fun p q => cross_disjointness _ _ _ _ (exact_restriction p) (exact_restriction q))
  apply excess _ _ _ (by positivity) (mean_nonneg _) (mean_nonneg _)
  simpa only [Bits, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using bound

omit [DecidableEq K] in
theorem match_invariant (p : Equiv.Perm (Fin n)) (x : Slice n i) (q : Pattern n r s) :
    matchBlock n i r s K ((slices n i).perm p x) ((patterns n r s).perm p q) =
      matchBlock n i r s K x q := by
  change (if Agrees (moveSlice p x) (movePattern p q) then (1:K) else 0) =
    if Agrees x q then 1 else 0
  simp only [move_agrees]

omit [DecidableEq K] in
theorem disjoint_invariant (p : Equiv.Perm (Fin n)) (x : Slice n i) (y : Slice n j) :
    disjointBlock n i j K ((slices n i).perm p x) ((slices n j).perm p y) =
      disjointBlock n i j K x y := by
  change (if Disjoint (x.val.map p.toEmbedding) (y.val.map p.toEmbedding) then (1:K) else 0) =
    if Disjoint x.val y.val then 1 else 0
  simp only [disjoint_map]

theorem match_mean_product (hs : s ≤ i) (hr : r+i ≤ n)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Pattern n r s) K}
    (hm : Q*A = matchBlock n i r s K) :
    ((2:ℝ)^matchSize n i r s)^((Real.sqrt 5 - 2)/2) ≤ mean Q * mean A.transpose :=
  (match_hasBlock K hs hr).mean_product (slices _ _) (patterns _ _ _) match_invariant hm

theorem disjoint_mean_product (hs : i+j ≤ n)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Slice n j) K}
    (hm : Q*A = disjointBlock n i j K) :
    ((2:ℝ)^disjointSize n i j)^((Real.sqrt 5 - 2)/2) ≤ mean Q * mean A.transpose :=
  (disjoint_hasBlock K hs).mean_product (slices _ _) (slices _ _) disjoint_invariant hm

end FourierEndpoint.WireNetwork.LocalBlock
