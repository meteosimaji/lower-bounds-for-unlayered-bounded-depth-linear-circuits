import WireColumnTerms
import WireColumnPrice

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O J : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O] [Fintype J]

theorem entries_outer (x : O → K) (y : I → K) :
    entries (Matrix.vecMulVec x y) = nnz x * nnz y := by
  have row (o : O) : nnz (Matrix.vecMulVec x y o) = if x o ≠ 0 then nnz y else 0 := by
    by_cases h : x o = 0 <;> simp [h, nnz, nz, Matrix.vecMulVec_apply]
  unfold entries
  simp only [row]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  rfl

theorem gate_mass (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K)
    (p : ℕ) {q : ℕ} (hq : 0 < q) :
    mass (gateWeight Q p q) (gateTerms D Q A) ≤
      (entries D : ℝ) / p + (entries A : ℝ) / q := by
  let _ : Unique (Fin (2 - 1)) := inferInstanceAs (Unique (Fin 1))
  rw [mass, Fintype.sum_option]
  simp only [gateTerms, gateWeight, weight, Fintype.prod_unique, entries_outer]
  rw [show entries A = ∑ j, nnz (A j) from rfl, Nat.cast_sum]
  have hd : (∑ j, (nnz (A j) : ℝ)) / q = ∑ j, (nnz (A j) : ℝ) / q := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [hd]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  have h : (0 : ℝ) < max 1 ((q : ℝ) * nnz (Q.transpose j)) := by positivity
  push_cast
  apply (div_le_div_iff₀ h (by positivity)).mpr
  rw [mul_comm (nnz (Q.transpose j) : ℝ), mul_assoc, mul_comm _ (q : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

theorem direct_product (f : TensorPrice.{0,0} K ℝ 2) (cap : Cap f)
    (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hQ : ∀ j, nnz (Q.transpose j) ≠ 0 → p ≤ q * nnz (Q.transpose j)) :
    f.value (D + Q * A) ^ 2 ≤
      ((entries D : ℝ) / p + (entries A : ℝ) / q) *
      (q * (entries Q : ℝ) + p * ((Fintype.card O : ℝ) - Q.rank)) := by
  have hc := column_price (by decide : 2 ≤ 2) f cap
    (gateWeight_pos Q hp q) (gate_budget D Q A hp hQ)
  have he : entries Q.transpose = entries Q := by
    have aux {T : Type} [Fintype T] (v : T → K) :
        nnz v = ∑ i, if v i ≠ 0 then 1 else 0 := by
      unfold nnz nz
      rw [Finset.card_filter]
    simp only [entries, aux, Matrix.transpose_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : Q i j = 0 <;> simp [h]
  let _ : Unique (Fin (2 - 1)) := inferInstanceAs (Unique (Fin 1))
  rw [sum_gateTerms, Fintype.prod_unique, he, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_sub Q.rank_le_card_height] at hc
  refine hc.trans (mul_le_mul_of_nonneg_right (gate_mass D Q A p hq) ?_)
  have h : (Q.rank : ℝ) ≤ Fintype.card O := Nat.cast_le.mpr Q.rank_le_card_height
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr h))

end FourierEndpoint.WireNetwork.Marked
