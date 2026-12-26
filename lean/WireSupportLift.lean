import WireSupport
import Mathlib.FieldTheory.Finite.Basic

open Finset

namespace FourierEndpoint.WireNetwork.SupportLift

variable {K I J O B : Type} [Field K] [Fintype J] [Fintype B] [DecidableEq B]

def row (f : B → K →+* K) (v : J → K) (j : B → J) : K :=
  ∏ i, f i (v (j i))

def left (f : B → K →+* K) (Q : Matrix O J K) : Matrix O (B → J) K :=
  Matrix.of fun x => row f (Q x)

def right (f : B → K →+* K) (A : Matrix J I K) : Matrix (B → J) I K :=
  Matrix.of fun j y => row f (A.transpose y) j

theorem lift_mul (f : B → K →+* K) (Q : Matrix O J K) (A : Matrix J I K)
    (x : O) (y : I) :
    (left f Q * right f A) x y = ∏ i, f i ((Q*A) x y) := by
  simp only [Matrix.mul_apply,map_sum,map_mul,left,right,Matrix.of_apply,
    Matrix.transpose_apply,row]
  rw [Fintype.prod_sum (κ := fun _ : B => J)]
  simp only [prod_mul_distrib]

theorem nnz_row [DecidableEq K] (f : B → K →+* K) (v : J → K) :
    nnz (row f v) ≤ nnz v ^ Fintype.card B := by
  have hs (j : ↥(nz (row f v))) (i : B) : j.val i ∈ nz v := by
    rw [mem_nz]
    intro h
    apply (mem_nz ..).mp j.property
    exact prod_eq_zero (mem_univ i) (by simp [h])
  let g : ↥(nz (row f v)) → B → ↥(nz v) := fun j i => ⟨j.val i,hs j i⟩
  have hg : Function.Injective g := by
    intro j k he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  simpa only [Fintype.card_fun,Fintype.card_coe,nnz] using Fintype.card_le_of_injective g hg

theorem geom_exponent (p r : ℕ) (hp : 1 ≤ p) :
    ∑ i : Fin r × Fin (p-1), p^i.1.val = p^r - 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (p ^ ·)]
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_mul,Nat.cast_sub hp,Nat.cast_sub (one_le_pow₀ hp)]
  push_cast
  rw [mul_geom_sum]

variable (K) (p r : ℕ) [ExpChar K p]

def conjugates (i : Fin r × Fin (p-1)) := iterateFrobenius K p i.1.val

theorem support_power [Fintype K] [DecidableEq K] (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    (x : K) :
    (∏ i : Fin r × Fin (p-1), conjugates K p r i x) = if x = 0 then 0 else 1 := by
  simp only [conjugates,iterateFrobenius_def]
  rw [prod_pow_eq_pow_sum,geom_exponent p r hp,← hc]
  split
  · subst x
    exact zero_pow (Nat.sub_ne_zero_of_lt (Fintype.one_lt_card))
  · exact FiniteField.pow_card_sub_one_eq_one _ ‹_›

variable {K p r} [Fintype K] [DecidableEq K]

theorem from_support {Q : Matrix O J K} {A : Matrix J I K} {M : Matrix O I K}
    {t u : ℕ} (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    (hs : ∀ x y, (if (Q*A) x y = 0 then 0 else 1) = M x y)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ∃ (L : Matrix O ((Fin r × Fin (p-1)) → J) K)
      (R : Matrix ((Fin r × Fin (p-1)) → J) I K),
      L*R = M ∧ (∀ x, nnz (L x) ≤ t ^ (r*(p-1))) ∧
      (∀ y, nnz (R.transpose y) ≤ u ^ (r*(p-1))) := by
  let f := conjugates K p r
  have h (v : J → K) : nnz (row f v) ≤ nnz v ^ (r*(p-1)) := by
    simpa using nnz_row f v
  refine ⟨left f Q,right f A,?_,fun x => (h _).trans (Nat.pow_le_pow_left (ht x) _),
    fun y => (h _).trans (Nat.pow_le_pow_left (hu y) _)⟩
  ext x y
  rw [lift_mul]
  exact (support_power K p r hp hc _).trans (hs x y)

end FourierEndpoint.WireNetwork.SupportLift
