import WireWalshSign
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def signs (n : ℕ) : Matrix (Cube n) (Cube n) ℤ :=
  Matrix.of fun x y => (-1) ^ (∑ i, x i * y i).val

variable {k n : ℕ}

theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube,ZMod.card]

theorem card_double (k : ℕ) : Fintype.card (Cube (k+k)) = (2^k)^2 := by
  rw [card_cube,pow_add,sq]

theorem signs_unit (x y : Cube n) : signs n x y = 1 ∨ signs n x y = -1 := by
  have h (a : ZMod 2) : (-1:ℤ)^a.val = 1 ∨ (-1:ℤ)^a.val = -1 := by
    revert a
    decide
  exact h _

private theorem signs_symm (x y : Cube n) : signs n x y = signs n y x := by
  simp only [signs,Matrix.of_apply,mul_comm]

private theorem signs_product (a : Cube n) (s : Finset (Fin n)) :
    (-1:ℤ) ^ (∑ i ∈ s, a i).val = ∏ i ∈ s, (-1:ℤ) ^ (a i).val := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,← ih,ZMod.val_add,← neg_one_pow_eq_pow_mod_two,pow_add]

private theorem signs_bit (a b : ZMod 2) :
    ∑ i : ZMod 2, (-1:ℤ) ^ (i*a).val * (-1:ℤ) ^ (i*b).val =
      if a = b then 2 else 0 := by
  rw [show (univ : Finset (ZMod 2)) = {0,1} by decide,
    sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  revert a b
  decide

theorem signs_orthogonal (n : ℕ) : OrthogonalSigns (signs n) := by
  refine ⟨signs_unit,fun y z => ?_⟩
  have h (x y : Cube n) : signs n x y = ∏ i, (-1:ℤ) ^ (x i * y i).val :=
    signs_product (fun i => x i * y i) univ
  simp only [h,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ZMod 2) (fun i x =>
    (-1:ℤ) ^ (x*y i).val * (-1:ℤ) ^ (x*z i).val)]
  simp_rw [signs_bit]
  by_cases he : y = z
  · simp [he]
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def bent (k : ℕ) (x : Cube (k+k)) : ℤ :=
  signs k ((Fin.appendEquiv k k).symm x).1 ((Fin.appendEquiv k k).symm x).2

theorem bent_unit (x : Cube (k+k)) : bent k x = 1 ∨ bent k x = -1 :=
  signs_unit _ _

private theorem signs_append (x y : Cube k × Cube k) :
    signs (k+k) (Fin.appendEquiv k k x) (Fin.appendEquiv k k y) =
      signs k x.1 y.1 * signs k x.2 y.2 := by
  simp only [signs,Matrix.of_apply,Fin.appendEquiv_apply,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right]
  rw [ZMod.val_add,← neg_one_pow_eq_pow_mod_two,pow_add]

theorem bent_transform (x : Cube (k+k)) :
    ∑ y, signs (k+k) x y * bent k y = (2:ℤ)^k * bent k x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv k k).surjective x
  rw [← (Fin.appendEquiv k k).sum_comp, Fintype.sum_prod_type]
  simp only [signs_append,bent,Equiv.symm_apply_apply]
  have inner (r : Cube k) :
      (∑ s, signs k a r * signs k b s * signs k r s) =
        if b = r then (2:ℤ)^k * signs k a r else 0 := by
    calc
      _ = signs k a r * (∑ s, signs k s b * signs k s r) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        rw [mul_assoc, signs_symm b s, signs_symm r s]
      _ = _ := by
        rw [(signs_orthogonal k).2,card_cube]
        split <;> simp [mul_comm]
  simp_rw [inner]
  rw [Fintype.sum_ite_eq]

end FourierEndpoint.WireNetwork.RankOne
