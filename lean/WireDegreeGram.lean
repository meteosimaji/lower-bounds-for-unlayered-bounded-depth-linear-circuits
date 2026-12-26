import WireSandwichVolume

namespace FourierEndpoint.WireNetwork

open Finset Marked

variable {K I O J V : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype J] {d : ℕ}

theorem Marked.entries_weighted_pair [DecidableEq I] (A : Matrix O I K)
    (B : Matrix J I K) (z : I → K) :
    entries (A * Matrix.diagonal z * B.transpose) ≤
      ∑ i, nnz (A.transpose i) * nnz (B.transpose i) := by
  let T (i : I) := Matrix.of fun o j => A o i * z i * B j i
  have ht : A * Matrix.diagonal z * B.transpose = ∑ i, T i := by
    ext o j
    rw [Matrix.mul_apply]
    simp [T, Matrix.mul_diagonal, Matrix.sum_apply]
  rw [ht]
  refine (entries_sum _ _).trans (sum_le_sum fun i _ => ?_)
  change ∑ o, nnz (T i o) ≤ (nz (A.transpose i)).card * nnz (B.transpose i)
  rw [← smul_eq_mul, ← sum_const, nz, sum_filter]
  refine sum_le_sum fun o _ => ?_
  by_cases ha : A o i = 0
  · simp [T, nnz, nz, ha]
  rw [ite_eq_left (by simpa using ha : A.transpose i o ≠ 0)]
  apply card_le_card
  intro j hj
  rw [mem_nz, show T i o j = A o i * z i * B j i from rfl] at hj
  rw [mem_nz,Matrix.transpose_apply]
  exact right_ne_zero_of_mul hj

theorem Marked.entries_degree_bound (Q : Matrix O J K) (t : ℕ) (ht : ∀ o, nnz (Q o) ≤ t) :
    entries Q ≤ Fintype.card O * t := by
  unfold entries
  simpa only [sum_const, card_univ, smul_eq_mul] using
    sum_le_sum (s:=univ) (fun o _ => ht o)

theorem Marked.entries_weighted_gram [DecidableEq I] (A : Matrix J I K)
    (z : I → K) (u : ℕ) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    entries (A * Matrix.diagonal z * A.transpose) ≤ Fintype.card I * u^2 := by
  refine (entries_weighted_pair A A z).trans ?_
  simpa only [sum_const, card_univ, smul_eq_mul, pow_two] using
    sum_le_sum (s:=univ) (fun i _ => Nat.mul_le_mul (hu i) (hu i))

namespace Net

variable [Fintype V] [DecidableEq I] (G : Net K J O V d)

theorem price_degree_gram (A : Matrix J I K) (z : I → K)
    (p : TensorPrice.{0,0} K ℝ (d+(1+d))) (cap : Cap p) :
    p.value ((G.transfer univ * A) * Matrix.diagonal z * (G.transfer univ * A).transpose) ^
      (2*d+1) ≤ (↑(∑ i, nnz (A.transpose i)^2) : ℝ) *
        ((↑(G.wires univ + (d-1) * Fintype.card O) : ℝ) / d)^(2*d) := by
  have hg := G.price_middle (A * Matrix.diagonal z * A.transpose) p cap
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc] at hg ⊢
  refine hg.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  simpa only [pow_two, Matrix.mul_assoc] using entries_weighted_pair A A z

theorem price_degree_bound (Q : Matrix O J K) (A : Matrix J I K) (z : I → K)
    (p : TensorPrice.{0,0} K ℝ 3) (cap : Cap p) {t u : ℕ}
    (ht : ∀ o, nnz (Q o) ≤ t) (hu : ∀ i, nnz (A.transpose i) ≤ u) :
    p.value ((Q * A) * Matrix.diagonal z * (Q * A).transpose) ^ 3 ≤
      (Fintype.card I : ℝ) * Fintype.card O ^ 2 * ((u:ℝ)*t)^2 := by
  have hg := (Dense.completeNet (d := 1) (by decide) Q).price_degree_gram A z p cap
  have hw : (Dense.completeNet (d := 1) (by decide) Q).wires univ = entries Q := by
    simp [Dense.completeNet, wires, inside, bypass, entries]
  have hs : ∑ i, nnz (A.transpose i)^2 ≤ Fintype.card I * u^2 := by
    simpa only [sum_const, card_univ, smul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => Nat.pow_le_pow_left (hu i) 2)
  rw [Dense.complete_transfer,hw] at hg
  simp only [Nat.sub_self,zero_mul,add_zero,Nat.cast_one,div_one,mul_one] at hg
  refine hg.trans ((mul_le_mul (Nat.cast_le.mpr hs)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (entries_degree_bound Q t ht)) _)
    (by positivity) (by positivity)).trans ?_)
  push_cast
  exact le_of_eq (by ring)

end Net

end FourierEndpoint.WireNetwork
