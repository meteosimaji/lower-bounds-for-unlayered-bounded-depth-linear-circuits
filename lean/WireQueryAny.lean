import WireQueryBinary
import WireQueryBound
import WireSubsetAny

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open BinaryPhase Spectral

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J] {a n k t u : ℕ}

theorem extension_table {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hm : Q*A = table n k K) (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (ha : a ≤ n) (hk : k ≤ n) [DecidableEq (AlgebraicClosure K)] :
    ∃ (L : Matrix (Bits a) J (AlgebraicClosure K)) (R : Matrix J (Bits a) (AlgebraicClosure K)),
      (∀ x, nnz (L x) ≤ t) ∧
      (∀ b, nnz (R.transpose b) ≤ 2 ^ allowance n k b * u) ∧
      (∀ x, wt x ≤ k → ∀ b, (L*R) x b = subsetMatrix a (AlgebraicClosure K) x b) := by
  let f := algebraMap K (AlgebraicClosure K)
  have hf : Q.map f * A.map f = table n k (AlgebraicClosure K) := by
    rw [← Matrix.map_mul, hm]
    ext x q
    simp [table]
  exact restrict_table hf (fun x => (nnz_mapField f (Q x)).trans_le (ht x))
    (fun q => (nnz_mapField f (A.transpose q)).trans_le (hu q)) ha hk

omit [DecidableEq K] in
theorem binaryPatch_price [Infinite K] {c : K} (hc : c ≠ 0) (hc' : c ≠ 1)
    (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K) (h : a ≤ 2*k)
    (hs : ∀ x, wt x ≤ k → ∀ b, (L*R) x b = subsetMatrix a K x b) :
    Phi K 3 (∑ p, binaryPatch c k L R p) = ((2:ℝ)^a) ^ exponent 3 := by
  rw [binaryPatch_sum hc L R h hs, Phi_power hc hc' _ (by decide)]

theorem mask_bound_all {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hm : Q*A = table n k K) (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    (4:ℝ)^(n-k) * (((2:ℝ)^a) ^ exponent 3)^3 ≤
      64 * ((4:ℝ)^(n-k) * 2^a + 5^a) * (u:ℝ)^2 * ((2:ℝ)^a*t)^2 := by
  classical
  obtain ⟨L,R,hl,hr,hs⟩ := extension_table hm ht hu ha hk
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset (AlgebraicClosure K))
  simp at hc
  exact bound_of_corners R ha hk hr (binaryLeft c k L) (binaryRight c k L)
    (fun p => weights a (turn (turn c p.1) p.2))
    (fun p x => (shifted_nnz k L p.1 _ x).trans (hl _))
    (fun p y => (shifted_nnz k L p.2 _ y).trans (hl _))
    (binaryPatch_price hc.1 hc.2 L R h hs)

end FourierEndpoint.WireNetwork.PartialMatch
