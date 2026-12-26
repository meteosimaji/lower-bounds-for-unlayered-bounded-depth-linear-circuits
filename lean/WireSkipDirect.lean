import WireAmplify

/-! Additive direct-wire charge and scalar deficit arithmetic.
The proofs use the integer-power tangent bound from WireCost. -/
namespace FourierEndpoint.WireNetwork

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Young's inequality in the denominator-free form needed by the
first-missing-layer bound. -/
theorem young_nat {d : ℕ} (hd : 2 ≤ d) {x c k : R}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (h : x^d ≤ c^(d-1)*k) :
    (d : R)*x ≤ k + ((d-1 : ℕ) : R)*c := by
  cases d with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    simp only [Nat.succ_sub_one] at h ⊢
    rcases hc.eq_or_lt with hz | hp
    · rw [← hz,zero_pow hn.ne',zero_mul] at h
      have hzero : x = 0 := by
        by_contra he
        exact (pow_pos (lt_of_le_of_ne hx (Ne.symm he)) _).not_ge h
      simp [hzero,← hz,hk]
    · have ht := power_tangent n c x hc hx
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_right _ (pow_pos hp n)
      calc
        _ ≤ x^(n+1) + (n : R)*c^(n+1) := ht
        _ ≤ c^n*k + (n : R)*c^(n+1) := add_le_add_left h _
        _ = _ := by rw [pow_succ c]; ring

section Direct

variable {K I O : Type*} [CommRing K] [Nontrivial K] [DecidableEq K]
  [Fintype I] [Fintype O] {d : ℕ} {φ : Matrix O I K → R}

/-- A direct matrix Z can be paid for by the original edges and d−1
units per output, grouping all direct edges into one star per row. -/
theorem UnitPrice.direct_price (p : UnitPrice φ d) (hd : 0 < d) (Z : Matrix O I K) :
    (d : R) * φ Z ≤ ((∑ o, nnz (Z o) : ℕ) : R) +
      ((d-1 : ℕ) : R) * (Fintype.card O : R) := by
  classical
  let e (i j : O) : K := if i = j then 1 else 0
  have card (i : O) : nnz (e i) = 1 := by
    have h : nz (e i) = {i} := by
      ext j
      simp [mem_nz,e,eq_comm]
    rw [nnz,h,card_singleton]
  have split : (∑ i, Matrix.vecMulVec (e i) (Z i)) = Z := by
    ext o j
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply,e]
  have subadd : ∀ s : Finset O,
      φ (∑ i ∈ s, Matrix.vecMulVec (e i) (Z i)) ≤
      ∑ i ∈ s, φ (Matrix.vecMulVec (e i) (Z i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [p.zero]
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact (p.add _ _).trans (add_le_add_right ih _)
  have hrow (i : O) : (d : R) * φ (Matrix.vecMulVec (e i) (Z i)) ≤
      (nnz (Z i) : R) + (d-1 : ℕ) := by
    have hpow := p.outer (e i) (Z i)
    rw [card,Nat.cast_one,one_mul] at hpow
    have ht := power_tangent (d-1) (1 : R) (φ (Matrix.vecMulVec (e i) (Z i)))
      (by norm_num) (p.pos _)
    simp only [one_pow,mul_one] at ht
    have heq : (((d-1 : ℕ) : R)+1) = (d : R) := by
      exact_mod_cast (Nat.sub_add_cancel hd : d - 1 + 1 = d)
    rw [heq,Nat.sub_add_cancel hd] at ht
    exact ht.trans (add_le_add_left hpow _)
  calc
    _ = (d : R) * φ (∑ i, Matrix.vecMulVec (e i) (Z i)) := by rw [split]
    _ ≤ (d : R) * (∑ i, φ (Matrix.vecMulVec (e i) (Z i))) :=
      mul_le_mul_of_nonneg_left (subadd univ) (Nat.cast_nonneg _)
    _ = ∑ i, (d : R) * φ (Matrix.vecMulVec (e i) (Z i)) := Finset.mul_sum _ _ _
    _ ≤ ∑ i, ((nnz (Z i) : R) + ((d-1 : ℕ) : R)) := sum_le_sum (fun i _ => hrow i)
    _ = _ := by rw [sum_add_distrib, Nat.cast_sum, sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card O : R)]

end Direct

/-- Relative deficit from a first-missing-layer estimate. T counts the
types, N bounds the rank, and s is the number of wires. -/
theorem relative_deficit_first_missing {d : ℕ} (hd : 2 ≤ d)
    {a s z e T N δ : R}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hT : 0 ≤ T) (hN : 0 ≤ N) (hδ : 0 ≤ δ)
    (estimate : (d : R)*a + z ≤ s + (d : R)*e)
    (error : e^d ≤ T^(d-1)*N*s^(d-2)*z)
    (large : T^(d-1)*N*(d : R)^(d-2) ≤ δ^(d-1)*a) :
    ((d : R) - ((d-1 : ℕ) : R)*δ)*a ≤ s := by
  by_cases high : (d : R)*a ≤ s
  · calc
      _ ≤ (d : R)*a := mul_le_mul_of_nonneg_right
        (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hδ)) ha
      _ ≤ _ := high
  have hsmall : s ≤ (d : R)*a := le_of_not_ge high
  have hcoeff : T^(d-1)*N*s^(d-2) ≤ (δ*a)^(d-1) := by
    calc
      _ ≤ T^(d-1)*N*((d : R)*a)^(d-2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsmall _)
          (mul_nonneg (pow_nonneg hT _) hN)
      _ = T^(d-1)*N*(d : R)^(d-2)*a^(d-2) := by rw [mul_pow]; ring
      _ ≤ δ^(d-1)*a*a^(d-2) := mul_le_mul_of_nonneg_right large (pow_nonneg ha _)
      _ = (δ*a)^(d-1) := by
        rw [mul_pow, mul_assoc, ← pow_succ', show d-2+1=d-1 by omega]
  have hprod : e^d ≤ (δ*a)^(d-1)*z :=
    error.trans (mul_le_mul_of_nonneg_right hcoeff hz)
  have hy := young_nat hd he (mul_nonneg hδ ha) hz hprod
  linear_combination estimate + hy

/-- Stability: an estimate paid by the skipped edges implies that the
number of skipped edges is small when the total size is near the target.
The scalar c is any certified upper bound on the rescaled Young parameter. -/
theorem stability_first_missing {d : ℕ} (hd : 2 ≤ d)
    {a s z e C c : R}
    (hz : 0 ≤ z) (he : 0 ≤ e) (hc : 0 ≤ c)
    (estimate : (d : R)*a + z ≤ s + (d : R)*e)
    (error : e^d ≤ C*z)
    (cert : 2*C ≤ c^(d-1)) :
    z ≤ 2*(s-(d : R)*a) + 2*((d-1 : ℕ) : R)*c := by
  have h : e^d ≤ c^(d-1)*(z/2) := by
    calc
      _ ≤ C*z := error
      _ = (2*C)*(z/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cert (by positivity)
  have hy := young_nat hd he hc (by positivity : 0 ≤ z/2) h
  linear_combination 2 * estimate + 2 * hy

end FourierEndpoint.WireNetwork
