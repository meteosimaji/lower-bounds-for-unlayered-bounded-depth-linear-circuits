import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite arithmetic underlying the stability of adjacent cut sizes.
The nonnegative square-root variables can subsequently be instantiated by real roots;
this lemma itself is independent of spectral prices and of any analytic power. -/
namespace FourierEndpoint.FirstSkip

open scoped BigOperators

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem layer_balance_squared (s : Finset ι) (r : ι → R) (t L : R)
    (hs : ∑ i ∈ s, r i ^ 2 = (s.card : R) * t ^ 2)
    (hL : (s.card : R) ^ 2 * L ≤ (∑ i ∈ s, r i) ^ 2) :
    (∑ i ∈ s, |r i ^ 2 - t ^ 2|) ^ 2 ≤
      4 * (s.card : R) ^ 2 * t ^ 2 * (t ^ 2 - L) := by
  have hterm (i : ι) : |r i ^ 2 - t ^ 2| = |r i - t| * |r i + t| := by
    rw [← abs_mul]
    congr 1
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |r i - t|) (fun i => |r i + t|)
  simp only [sq_abs] at hc
  simp_rw [← hterm] at hc
  have hminus : ∑ i ∈ s, (r i - t)^2 = 2 * (s.card : R) * t^2 - 2 * t * (∑ i ∈ s, r i) := by
    simp_rw [show ∀ i, (r i - t)^2 = r i^2 + t^2 - (2*t)*r i by intro i; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hs]
    ring
  have hplus : ∑ i ∈ s, (r i + t)^2 = 2 * (s.card : R) * t^2 + 2 * t * (∑ i ∈ s, r i) := by
    simp_rw [show ∀ i, (r i + t)^2 = r i^2 + t^2 + (2*t)*r i by intro i; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hs]
    ring
  rw [hminus, hplus] at hc
  refine hc.trans ?_
  have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * t^2 by exact mul_nonneg (by norm_num) (sq_nonneg t))
  nlinarith only [hh]

end FourierEndpoint.FirstSkip

#print axioms FourierEndpoint.FirstSkip.layer_balance_squared
