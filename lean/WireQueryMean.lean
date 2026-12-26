import WireMaskMean
import WireQueryOrbit
import WireQueryTreePrice

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open BinaryPhase Spectral Marked OrbitCover

variable {K J L : Type} [Field K] [Fintype J] [DecidableEq K] [Field L] [DecidableEq L]
    {a k n r : ℕ}

private theorem one_support {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    nnz ((1 : Matrix I I L) i) ≤ 1 := by
  have he : nz ((1 : Matrix I I L) i) ⊆ {i} := by
    intro j hj
    simp [Matrix.one_apply,mem_nz] at hj
    exact mem_singleton.mpr hj.symm
  exact (card_le_card he).trans (card_singleton _).le

private theorem use_mask {φ : K →* K} (hl : DegreeLift φ r) (f : K →+* L)
    (Q : Matrix (Bits n) J K) (A : Matrix J (Query n k) K)
    (hh : ∀ x y, φ ((Q*A) x y) = table n k K x y)
    (c : L) (p : ZMod 2)
    (X : Matrix (Bits a) (Bits n) L) (T : Matrix (Query n k) (Bits a) L) :
    Phi L 3 (half c k (X * table n k L) T p)^3 *
      ((Fintype.card (Bits n):ℝ)*Fintype.card (Query n k))^(2*r) ≤
      (entries (keepRows k X p):ℝ) * entries (T * Matrix.diagonal (weights a (turn c p)) *
        T.transpose) * entries (scaleRows c X p) *
        ((entries Q:ℝ) * entries A.transpose)^(2*r) := by
  classical
  have b := mask_mean hl f (table n k K) (bitAction n k) (queryAction n k) (table_moves K)
    Q A hh (T * Matrix.diagonal (weights a (turn c p)) * T.transpose)
    (keepRows k X p) (scaleRows c X p)
  have eq : (table n k K).map f = table n k L := by ext; simp [table]
  have left : keepRows k X p * table n k L = keepRows k (X * table n k L) p := by
    ext x q
    by_cases h : flipBit k x = p <;> simp [keepRows,shifted,Matrix.mul_apply,h]
  have right : scaleRows c X p * table n k L = scaleRows c (X * table n k L) p := by
    ext
    simp only [scaleRows,Matrix.mul_apply,Matrix.of_apply,mul_sum,mul_assoc]
  rw [eq,left,right] at b
  simpa only [half,Matrix.transpose_mul,Matrix.mul_assoc] using b

theorem tree_image {φ : K →* K} (hl : DegreeLift φ r)
    (Q : Matrix (Bits n) J K) (A : Matrix J (Query n k) K)
    (hh : ∀ x y, φ ((Q*A) x y) = table n k K x y)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    (3:ℝ)^(n-k) * (((2:ℝ)^a)^exponent 3)^3 *
      ((Fintype.card (Bits n):ℝ) * Fintype.card (Query n k))^(2*r) ≤
      4 * ((3:ℝ)^(n-k)*2^a + 4^a) * ((2:ℝ)^a)^2 *
        ((entries Q:ℝ) * entries A.transpose)^(2*r) := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let e := Fin.castLEEmb ha
  let X := Matrix.of fun x : Bits a => (1 : Matrix (Bits n) (Bits n) L) (embed e x)
  have ht : ∀ x, nnz (X x) ≤ 1 := fun x => one_support (embed e x)
  have hs : ∀ y, nnz ((1 : Matrix (Query n k) (Query n k) L).transpose y) ≤ 1 := by
    rw [Matrix.transpose_one]
    exact one_support
  obtain ⟨T,hT,hz⟩ := tree_middle (Matrix.mul_one (table n k L)) hs e hk
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset L)
  simp at hc
  have basis (x : Bits a) (q : Query n k) :
      (X * table n k L) x q = table n k L (embed e x) q := by
    simp [X,Matrix.mul_apply,Matrix.one_apply]
  let P := half c k (X * table n k L) T
  have eq : Phi L 3 (∑ p, P p) = ((2:ℝ)^a)^exponent 3 := by
    have fold : ∑ p, P p = power c a := by
      apply half_sum hc.1 _ _ h
      intro x b
      rw [Matrix.mul_apply]
      simp only [basis]
      exact hT x b
    rw [fold,Phi_power hc.1 hc.2 _ (by decide)]
  have hsum : Phi L 3 (∑ p, P p) ≤ ∑ p, Phi L 3 (P p) :=
    price_sum (tensorPrice (canonicalPlane L) (canonicalPlane_laws L) 3 (by decide)) univ P
  let B := (3:ℝ)^(n-k) * 2^a + 4^a
  let D := ((Fintype.card (Bits n):ℝ) * Fintype.card (Query n k))^(2*r)
  let F := ((entries Q:ℝ)*entries A.transpose)^(2*r)
  have part (p : ZMod 2) :
      (3:ℝ)^(n-k) * (Phi L 3 (P p)^3 * D) ≤
        entries (keepRows k X p) * B * ((2:ℝ)^a) * F := by
    let z := weights a (turn c p)
    let b := entries (T * Matrix.diagonal z * T.transpose)
    have hb : (3:ℝ)^(n-k) * b ≤ B := by
      unfold B b
      exact_mod_cast (show 3^(n-k) * entries (T * Matrix.diagonal z * T.transpose) ≤
        3^(n-k)*2^a + 4^a by simpa using hz z)
    have hy : (entries (scaleRows c X p) : ℝ) ≤ (2:ℝ)^a := by
      simpa using (Nat.cast_le (α:=ℝ)).mpr (scale_bound c X ht p)
    refine (mul_le_mul_of_nonneg_left (use_mask hl f Q A hh c p X T) (by positivity :
      0 ≤ (3:ℝ)^(n-k))).trans ?_
    calc
      _ = entries (keepRows k X p) * ((3:ℝ)^(n-k) * b) * entries (scaleRows c X p) * F := by
        unfold b z F
        ring
      _ ≤ _ := by unfold F; gcongr
  have h0 : (∑ p, (entries (keepRows k X p) : ℝ)) ≤ (2:ℝ)^a := by
    simpa using (Nat.cast_le (α:=ℝ)).mpr (keep_sum k X ht)
  rw [← eq]
  have v := (pow_le_pow_left₀ (price_nonneg _ _ _) hsum 3).trans
    (sum_two_cube _ (fun _ => price_nonneg _ _ _))
  have tot := sum_le_sum (s:=univ) (fun p _ => part p)
  rw [← mul_sum, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul] at tot
  calc
    _ ≤ (3:ℝ)^(n-k) * (4 * ∑ p, Phi L 3 (P p)^3) * D := by unfold D; gcongr; exact v
    _ = 4 * ((3:ℝ)^(n-k) * ((∑ p, Phi L 3 (P p)^3) * D)) := by ring
    _ ≤ 4 * ((∑ p, (entries (keepRows k X p) : ℝ)) * B * 2^a * F) :=
      mul_le_mul_of_nonneg_left tot (by norm_num)
    _ ≤ 4 * ((2:ℝ)^a * B * 2^a * F) := by unfold B F; gcongr
    _ = _ := by unfold B F; ring

theorem tree_mean {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hm : Q * A = table n k K) (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    (3:ℝ)^(n-k) * (((2:ℝ)^a)^exponent 3)^3 *
      ((Fintype.card (Bits n):ℝ) * Fintype.card (Query n k))^2 ≤
      4 * ((3:ℝ)^(n-k)*2^a + 4^a) * ((2:ℝ)^a)^2 *
        ((entries Q:ℝ) * entries A.transpose)^2 :=
  tree_image (identity_lift K) Q A (fun x y => congrFun (congrFun hm x) y) ha hk h

theorem tree_support_mean {p : ℕ} [Fintype K] [ExpChar K p]
    (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hm : ∀ x y, (Q*A) x y ≠ 0 ↔ aligns x y)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    (3:ℝ)^(n-k) * (((2:ℝ)^a)^exponent 3)^3 *
      ((Fintype.card (Bits n):ℝ) * Fintype.card (Query n k))^(2*(r*(p-1))) ≤
      4 * ((3:ℝ)^(n-k)*2^a + 4^a) * ((2:ℝ)^a)^2 *
        ((entries Q:ℝ) * entries A.transpose)^(2*(r*(p-1))) := by
  apply tree_image (indicator_lift hp hc) Q A _ ha hk h
  intro x y
  change (if (Q*A) x y = 0 then (0:K) else 1) = _
  have he := hm x y
  unfold aligns at he
  simp only [table,Matrix.of_apply,← he,Ne,ite_not]

end FourierEndpoint.WireNetwork.PartialMatch
