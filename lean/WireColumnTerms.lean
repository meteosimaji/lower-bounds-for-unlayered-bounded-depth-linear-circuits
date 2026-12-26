import WireColumnCompletion

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O J : Type} [Field K]

def gateTerms (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K) :
    Option J → Matrix O I K
  | none => D
  | some j => Matrix.vecMulVec (Q.transpose j) (A j)

theorem sum_gateTerms [Fintype J] (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K) :
    (∑ j, gateTerms D Q A j) = D + Q * A := by
  rw [Fintype.sum_option]
  ext o i
  simp only [gateTerms, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.transpose_apply, Matrix.mul_apply]

variable [DecidableEq K] [Fintype O]

def gateWeight (Q : Matrix O J K) (p q : ℕ) : Option J → Tag 2
  | none => fun _ => p
  | some j => fun _ => max 1 (q * nnz (Q.transpose j))

theorem gateWeight_pos (Q : Matrix O J K) {p : ℕ} (hp : 0 < p) (q : ℕ) :
    ∀ j h, 0 < gateWeight Q p q j h := by
  rintro (_ | j) h
  · exact hp
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

variable [Fintype J]

theorem gate_budget (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K)
    {p q : ℕ} (hp : 0 < p) (hQ : ∀ j, nnz (Q.transpose j) ≠ 0 → p ≤ q * nnz (Q.transpose j))
    (h : Fin (2 - 1)) :
    ColumnBudget (gateWeight Q p q) (gateTerms D Q A) h
      (q * entries Q.transpose + p * (Fintype.card O - Q.rank)) := by
  classical
  obtain ⟨E, _, V, Y, card, col, hd⟩ := complete_columns D Q
  let g : J ⊕ E → ℕ := Sum.elim (fun j => q * nnz (Q.transpose j)) (fun _ => p)
  let Z : Option J → Matrix (J ⊕ E) I K := fun u =>
    Option.elim u Y (fun j => Matrix.of fun b i => if b = .inl j then A j i else 0)
  refine ⟨J ⊕ E, inferInstance, g, V, Z, ?_, ?_, ?_⟩
  · have hc : Fintype.card O - Q.rank = Fintype.card E := by omega
    rw [Fintype.sum_sum_type, hc, entries, mul_sum]
    simp only [g, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    exact le_of_eq (by ring)
  · rintro (_ | j)
    · exact hd
    ext o i
    simp [Z, gateTerms, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_ite, col]
  have pay (j : J) (o : O) (hv : V o (.inl j) ≠ 0) : p ≤ q * nnz (Q.transpose j) := by
    rw [col] at hv
    exact hQ j (card_pos.mpr ⟨o, (mem_nz (Q.transpose j) o).mpr hv⟩).ne'
  rintro (_ | j) k o i ne
  · cases k with
    | inl l => exact pay l o (left_ne_zero_of_mul ne)
    | inr _ => exact le_rfl
  have e : k = .inl j := by
    by_contra he
    exact ne (by simp [Z, he])
  subst k
  exact max_le (hp.trans_le (pay j o (left_ne_zero_of_mul ne))) le_rfl

end FourierEndpoint.WireNetwork.Marked
