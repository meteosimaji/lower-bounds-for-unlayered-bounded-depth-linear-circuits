import WireTranslateMean
import WirePairedQuery
import WireTreeRate

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open PartialMatch

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J]
    {k m n i j r p a : ℕ}
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Slice n j) K}

theorem paired_restriction (hn : 2*i+m = n) (hj : k+m = j) (hk : k ≤ i) :
    ∃ (L : Matrix (Bits i) J K) (R : Matrix J (Query i k) K)
      (f : Bits i → Slice n i) (g : Query i k → Slice n j),
      (∀ x q, (L*R) x q = (Q*A) (f x) (g q)) ∧
      (∀ x q, Avoids (f x) (g q) ↔ aligns x q) ∧
      mean L * mean R.transpose ≤ mean Q * mean A.transpose := by
  classical
  have : Nonempty (Query i k) := Fintype.card_pos_iff.mp (by
    rw [query_count]
    exact Nat.mul_pos (Nat.choose_pos hk) (by positivity))
  obtain ⟨f,g,hfg⟩ := disjoint_contains_queries hn hj
  obtain ⟨u,b⟩ := simultaneous_means (slices n i) (slices n j) Q A f g
  let l := (slices n i).perm u ∘ f
  let h := (slices n j).perm u ∘ g
  refine ⟨Q.submatrix l id,A.submatrix id h,l,h,fun _ _ => rfl,?_,b⟩
  intro x q
  change Disjoint ((f x).val.map u.toEmbedding) ((g q).val.map u.toEmbedding) ↔ _
  rw [disjoint_map]
  exact hfg x q

theorem paired_rate (hn : 2*i+m = n) (hj : k+m = j) (hk : k ≤ i)
    (ha : a ≤ i) (ht : a ≤ 2*k)
    (hm : Q*A = disjointBlock n i j K) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      2 * Real.sqrt (1+(2:ℝ)^a/3^(i-k)) * (mean Q * mean A.transpose) := by
  obtain ⟨L,R,f,g,hfg,b,hb⟩ := paired_restriction (Q:=Q) (A:=A) hn hj hk
  have eq : L * R = table i k K := by
    ext x q
    rw [hfg,hm]
    simp only [disjointBlock,table,Matrix.of_apply]
    exact if_congr (b x q) rfl rfl
  exact (tree_degree_rate eq ha hk ht).trans (mul_le_mul_of_nonneg_left hb (by positivity))

theorem paired_support_rate [Fintype K] [ExpChar K p]
    (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    (hn : 2*i+m = n) (hj : k+m = j) (hk : k ≤ i)
    (ha : a ≤ i) (ht : a ≤ 2*k)
    (hm : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      2 * Real.sqrt (1+(2:ℝ)^a/3^(i-k)) * (mean Q * mean A.transpose)^(r*(p-1)) := by
  obtain ⟨L,R,f,g,hfg,b,hb⟩ := paired_restriction (Q:=Q) (A:=A) hn hj hk
  have eq : ∀ x q, (L*R) x q ≠ 0 ↔ aligns x q := fun x q => by
    rw [hfg,hm,b]
  exact (tree_indicator_rate hp hc eq ha hk ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (mean_nonneg _) (mean_nonneg _)) hb _) (by positivity))

end FourierEndpoint.WireNetwork.LocalBlock
