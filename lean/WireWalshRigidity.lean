import WireWalshFour
import WireMarkedFactor

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

variable {K T : Type} [Field K] [Fintype T] {k : ℕ}

theorem rank_le_one_iff (A : Matrix T T K) :
    A.rank ≤ 1 ↔ ∃ u v, A = Matrix.vecMulVec u v := by
  constructor
  · intro ha
    have h := Marked.rank_vectors A
    generalize A.rank = r at ha h
    obtain ⟨x,y,h⟩ := h
    match r with
    | 0 =>
      refine ⟨0,0,?_⟩
      ext i j
      simp [h]
    | 1 =>
      refine ⟨x 0,y 0,?_⟩
      ext i j
      simp [h,Matrix.vecMulVec_apply]
    | _ + 2 => omega
  rintro ⟨u,v,rfl⟩
  exact Matrix.rank_vecMulVec_le u v

variable [DecidableEq K]

def edits (M A : Matrix T T K) : ℕ := ∑ x, nnz ((M-A) x)

def bentMatrix (k : ℕ) (K : Type) [Field K] : Matrix (Cube (k+k)) (Cube (k+k)) K :=
  Matrix.vecMulVec (phase k K) (phase k K)

theorem bent_edits (h2 : (2:K) ≠ 0) (k : ℕ) :
    edits (had (k+k) K) (bentMatrix k K) = ((4^k)^2 - 4^k * 2^k) / 2 :=
  bentGate_bypass h2 k

theorem bent_row_edits (h2 : (2:K) ≠ 0) (x : Cube (k+k)) :
    nnz ((had (k+k) K - bentMatrix k K) x) = (4^k - 2^k) / 2 := by
  have h := corrections_row (had (k+k) K) (phase k K) (phase k K) x
  rw [card_order] at h
  have he := phase_row h2 x
  unfold bentMatrix
  omega

theorem bent_column_edits (h2 : (2:K) ≠ 0) (x : Cube (k+k)) :
    nnz ((had (k+k) K - bentMatrix k K).transpose x) = (4^k - 2^k) / 2 := by
  have e : (had (k+k) K - bentMatrix k K).transpose = had (k+k) K - bentMatrix k K := by
    ext i j
    simp only [Matrix.transpose_apply,Matrix.sub_apply,had,Matrix.map_apply,signs,
      Matrix.of_apply,bentMatrix,Matrix.vecMulVec_apply,mul_comm]
  rw [e,bent_row_edits h2]

theorem rigidity_one (h2 : (2:K) ≠ 0) (k : ℕ) :
    IsLeast {s | ∃ A, A.rank ≤ 1 ∧ edits (had (k+k) K) A = s}
      (((4^k)^2 - 4^k * 2^k) / 2) := by
  refine ⟨⟨bentMatrix k K, Matrix.rank_vecMulVec_le _ _, bent_edits h2 k⟩, ?_⟩
  rintro _ ⟨A,ha,rfl⟩
  obtain ⟨u,v,rfl⟩ := (rank_le_one_iff A).mp ha
  have h := (max_agreement h2 k).2 ⟨u,v,rfl⟩
  have he := corrections_count (had (k+k) K) u v
  rw [card_order] at he
  rw [mul_add,← sq] at h
  unfold edits
  omega

theorem row_rigidity_one (h2 : (2:K) ≠ 0) (k : ℕ) :
    IsLeast {s | ∃ A, A.rank ≤ 1 ∧ ∀ x, nnz ((had (k+k) K - A) x) ≤ s}
      ((4^k - 2^k) / 2) := by
  refine ⟨⟨bentMatrix k K, Matrix.rank_vecMulVec_le _ _,
    fun x => (bent_row_edits h2 x).le⟩, ?_⟩
  rintro s ⟨A,ha,h⟩
  have h1 := (rigidity_one h2 k).2 ⟨A,ha,rfl⟩
  rw [← bent_edits h2 k] at h1
  have he := h1.trans (sum_le_sum (s := univ) (fun x _ => h x))
  simp only [edits,bent_row_edits h2,sum_const,card_univ,smul_eq_mul,card_order] at he
  exact Nat.le_of_mul_le_mul_left he (by positivity)

end FourierEndpoint.WireNetwork.RankOne
