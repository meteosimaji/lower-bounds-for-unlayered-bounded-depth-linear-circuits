import WireQueryFold
import WireThreeVolume
import WireSubsetAny

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open BinaryPhase Spectral Marked

variable {K J : Type} [Field K] [Fintype J] [DecidableEq K] {a k t u n : ℕ} {c : K}

theorem sum_two_cube (f : ZMod 2 → ℝ) (h : ∀ p, 0 ≤ f p) :
    (∑ p, f p)^3 ≤ 4 * ∑ p, f p^3 := by
  rw [show (univ : Finset (ZMod 2)) = {0,1} by decide, sum_pair (by decide), sum_pair (by decide)]
  nlinarith [mul_nonneg (sq_nonneg (f 0-f 1)) (add_nonneg (h 0) (h 1))]

theorem half_price (p : ZMod 2) (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K) :
    Phi K 3 (half c k L R p)^3 ≤
      entries (keepRows k L p) *
      (entries (R * Matrix.diagonal (weights a (turn c p)) * R.transpose) : ℝ) *
      entries (scaleRows c L p) := by
  have h := three_volume (keepRows k L p)
    (R * Matrix.diagonal (weights a (turn c p)) * R.transpose) (scaleRows c L p).transpose
  rw [entries_transpose] at h
  simpa only [half, Matrix.transpose_mul, Matrix.mul_assoc] using h

theorem folded_price [Infinite K] (hc : c ≠ 0) (hc' : c ≠ 1)
    (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K)
    (h : a ≤ 2*k) (hs : ∀ x b, (L*R) x b =
      if wt b ≤ k then subsetMatrix a K x b else 0)
    (ht : ∀ x, nnz (L x) ≤ t)
    (hr : ∀ z : Bits a → K, 3^(n-k) * entries (R * Matrix.diagonal z * R.transpose) ≤
        (3^(n-k)*2^a + 4^a)*u^2) :
    (3:ℝ)^(n-k) * (((2:ℝ)^a) ^ exponent 3)^3 ≤
      4 * ((3:ℝ)^(n-k)*2^a + 4^a)*(u:ℝ)^2*((2:ℝ)^a*t)^2 := by
  let P := half c k L R
  have eq : Phi K 3 (∑ p, P p) = ((2:ℝ)^a)^exponent 3 := by
    rw [show ∑ p, P p = power c a from half_sum hc L R h hs,Phi_power hc hc' _ (by decide)]
  have sum : Phi K 3 (∑ p, P p) ≤ ∑ p, Phi K 3 (P p) :=
    price_sum (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) 3 (by decide)) univ P
  let B := ((3:ℝ)^(n-k) * 2^a + 4^a) * u^2
  let U := (2:ℝ)^a*t
  have part (p : ZMod 2) :
      (3:ℝ)^(n-k) * Phi K 3 (P p)^3 ≤ entries (keepRows k L p) * B * U := by
    let z := weights a (turn c p)
    let b := entries (R * Matrix.diagonal z * R.transpose)
    have hb : (3:ℝ)^(n-k) * b ≤ B := by
      unfold B b
      exact_mod_cast hr z
    have hy : (entries (scaleRows c L p) : ℝ) ≤ U := by
      unfold U
      exact_mod_cast scale_bound c L ht p
    refine (mul_le_mul_of_nonneg_left (half_price (c:=c) (k:=k) p L R) (by positivity :
      0 ≤ (3:ℝ)^(n-k))).trans ?_
    calc
      _ = entries (keepRows k L p) * ((3:ℝ)^(n-k) * b) * entries (scaleRows c L p) := by
        unfold b z
        ring
      _ ≤ _ := by gcongr
  have h0 : (∑ p, (entries (keepRows k L p) : ℝ)) ≤ U := by
    unfold U
    exact_mod_cast keep_sum k L ht
  rw [← eq]
  have v := (pow_le_pow_left₀ (price_nonneg _ _ _) sum 3).trans
    (sum_two_cube _ (fun _ => price_nonneg _ _ _))
  refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (3:ℝ)^(n-k))).trans ?_
  rw [mul_left_comm,mul_sum]
  have tot := sum_le_sum (s:=univ) (fun p _ => part p)
  rw [← sum_mul,← sum_mul] at tot
  refine (mul_le_mul_of_nonneg_left tot (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  calc
    _ ≤ 4 * (U * B * U) := by unfold B U at *; gcongr
    _ = _ := by unfold U B; ring

theorem tree_bound_all {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hm : Q*A = table n k K) (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    (3:ℝ)^(n-k) * (((2:ℝ)^a) ^ exponent 3)^3 ≤
      4 * ((3:ℝ)^(n-k)*2^a + 4^a)*(u:ℝ)^2*((2:ℝ)^a*t)^2 := by
  classical
  let e := Fin.castLEEmb ha
  let f := algebraMap K (AlgebraicClosure K)
  have hf : Q.map f * A.map f = table n k (AlgebraicClosure K) := by
    rw [← Matrix.map_mul, hm]
    ext x q
    simp [table]
  obtain ⟨R,hR,hz⟩ := tree_middle hf
    (fun q => (nnz_mapField f (A.transpose q)).trans_le (hu q)) e hk
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset (AlgebraicClosure K))
  simp at hc
  exact folded_price hc.1 hc.2 (Matrix.of fun x => Q.map f (embed e x)) R h
    (fun x b => by rw [Matrix.mul_apply]; exact hR x b)
    (fun x => (nnz_mapField f (Q (embed e x))).trans_le (ht _)) hz

end FourierEndpoint.WireNetwork.PartialMatch
