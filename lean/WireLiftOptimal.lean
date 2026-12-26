import WireSupportLift
import Mathlib.FieldTheory.Finite.GaloisField

open Finset

namespace FourierEndpoint.WireNetwork.SupportLift

variable {p r m : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem monomial_sum (g : Fin m → Fin r) (h : m < r*(p-1)) :
    (∑ x : Fin r → ZMod p, ∏ j, x (g j)) = 0 := by
  let d (i : Fin r) := (univ.filter fun j => g j = i).card
  have hm : (∑ i, d i) = m := by
    unfold d
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  obtain ⟨i,hi⟩ : ∃ i, d i < p - 1 := by
    by_contra! hh
    have he := sum_le_sum (s:=univ) (fun i _ => hh i)
    rw [hm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
    omega
  have hprod (x : Fin r → ZMod p) : ∏ j, x (g j) = ∏ i, x i ^ d i := by
    rw [← prod_fiberwise univ g (fun j => x (g j))]
    apply prod_congr rfl
    intro l _
    unfold d
    rw [← prod_const]
    exact prod_congr rfl fun j hj => congrArg x (mem_filter.mp hj).2
  simp_rw [hprod]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin r => ZMod p) (fun i y => y^d i)]
  apply prod_eq_zero (mem_univ i)
  exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rwa [ZMod.card])

theorem form_sum [Algebra (ZMod p) K] (f : Fin m → Fin r → K) (h : m < r*(p-1)) :
    (∑ x : Fin r → ZMod p, ∏ j, ∑ i, algebraMap (ZMod p) K (x i) * f j i) = 0 := by
  simp_rw [Fintype.prod_sum (κ:=fun _ : Fin m => Fin r)]
  rw [sum_comm]
  apply sum_eq_zero
  intro g _
  simp only [prod_mul_distrib,← map_prod]
  rw [← sum_mul,← map_sum,monomial_sum g h,map_zero,zero_mul]


variable [Fintype K] [CharP K p]

theorem additive_sum (hc : Fintype.card K = p ^ r) (h : m < r*(p-1))
    (f : Fin m → K →+ K) : (∑ x, ∏ j, f j x) = 0 := by
  let _ := ZMod.algebra K p
  have hr : Module.finrank (ZMod p) K = r := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    have e := Module.card_eq_pow_finrank (K:=ZMod p) (V:=K)
    rw [ZMod.card,hc] at e
    exact e.symm
  let b := Module.finBasisOfFinrankEq (ZMod p) K hr
  have hf (j : Fin m) (x : ZMod p) (i : Fin r) :
      f j (x • b i) = algebraMap (ZMod p) K x * f j (b i) := by
    rw [← ZMod.natCast_zmod_val x,Nat.cast_smul_eq_nsmul,map_nsmul,map_natCast,nsmul_eq_mul]
  rw [← b.equivFun.symm.toEquiv.sum_comp (fun x => ∏ j, f j x)]
  simp only [LinearEquiv.coe_toEquiv, Module.Basis.equivFun_symm_apply,map_sum,hf]
  exact form_sum (fun j i => f j (b i)) h

def degreeAtMost (K : Type) [Field K] [DecidableEq K] (m : ℕ) : Prop :=
  ∃ (l : ℕ) (a : Fin l → K) (k : Fin l → ℕ) (f : (i : Fin l) → Fin (k i) → K →+ K),
    (∀ i, k i ≤ m) ∧
    (∀ x : K, ∑ i, a i * ∏ j, f i j x = if x = 0 then 0 else 1)

variable [DecidableEq K]

theorem degree_lower (hc : Fintype.card K = p ^ r) (hm : degreeAtMost K m) :
    r*(p-1) ≤ m := by
  obtain ⟨l,a,k,f,hk,he⟩ := hm
  by_contra! lt
  have hs : ∑ x : K, (if x = 0 then (0:K) else 1) = 0 := by
    simp_rw [← he]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum,additive_sum hc ((hk i).trans_lt lt),mul_zero]
  have hr : 0 < r := by
    have hc' := Fintype.one_lt_card (α:=K)
    rw [hc] at hc'
    exact Nat.pos_of_ne_zero fun e => by simp [e] at hc'
  have hz (x : K) : (if x = 0 then (0:K) else 1) = 1 - (if x = 0 then 1 else 0) := by
    split <;> simp
  simp_rw [hz] at hs
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hc,Nat.cast_pow,
    CharP.cast_eq_zero K p,zero_pow hr.ne',zero_mul,Fintype.sum_ite_eq'] at hs
  exact zero_ne_one (sub_eq_zero.mp hs)

theorem degree_iff (hc : Fintype.card K = p ^ r) :
    degreeAtMost K m ↔ r*(p-1) ≤ m := by
  refine ⟨degree_lower hc,fun h => ?_⟩
  let e := finProdFinEquiv (m:=r) (n:=p-1)
  refine ⟨1,fun _ => 1,fun _ => r*(p-1),
    fun _ i => (conjugates K p r (e.symm i)).toAddMonoidHom,fun _ => h,?_⟩
  intro x
  rw [Fintype.sum_unique,one_mul]
  refine Eq.trans ?_ (support_power K p r (Fact.out : p.Prime).one_le hc x)
  exact e.symm.prod_comp (fun i => conjugates K p r i x)

end FourierEndpoint.WireNetwork.SupportLift
