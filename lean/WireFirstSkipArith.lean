import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-! Arithmetic end of the first-skipped-level argument: each class of paths
pays for itself out of its own skipping wires by weighted AM–GM.
Taken from the standalone note in `research/dot-first-missing-layer-20261225`
(PR #13); the statements are unchanged. -/

open Finset

namespace FourierEndpoint.FirstSkip

/-- Pay one skip class using its own wire budget. -/
theorem pay_class (d : ℕ) (hd : 2 ≤ d) {p k t : ℝ}
    (hp : 0 ≤ p) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (h : p ^ d ≤ k * t ^ (d-1)) :
    (d : ℝ) * p ≤ k + ((d-1 : ℕ) : ℝ) * t := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmpos : (0 : ℝ) < (d-1 : ℕ) := by exact_mod_cast (show 0 < d-1 by omega)
  let u : ℝ := 1 / (d : ℝ)
  let v : ℝ := ((d-1 : ℕ) : ℝ) / (d : ℝ)
  have hu : 0 ≤ u := div_nonneg (by norm_num) hdpos.le
  have hv : 0 ≤ v := div_nonneg hmpos.le hdpos.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    field_simp; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hu hv hk ht huv
  have hpow : (k ^ u * t ^ v)^d = k * t^(d-1) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk,
      show u * (d : ℝ) = 1 by dsimp [u]; field_simp,
      Real.rpow_one, ← Real.rpow_natCast (t ^ v), ← Real.rpow_mul ht,
      show v * (d : ℝ) = ((d-1 : ℕ) : ℝ) by dsimp [v]; field_simp,
      Real.rpow_natCast]
  have hle : p ≤ k ^ u * t ^ v := by
    apply (pow_le_pow_iff_left₀ hp (mul_nonneg (Real.rpow_nonneg hk _) (Real.rpow_nonneg ht _))
      (by omega : d ≠ 0)).mp
    simpa only [hpow] using h
  have hmean : p ≤ u*k + v*t := hle.trans hgm
  have hmul := mul_le_mul_of_nonneg_left hmean hdpos.le
  dsimp [u, v] at hmul
  have e : (d : ℝ) * (1 / (d : ℝ) * k + ((d-1 : ℕ) : ℝ) / (d : ℝ) * t) =
      k + ((d-1 : ℕ) : ℝ) * t := by field_simp
  simpa only [e] using hmul

/-- The real root normalizes the common factor of the local bound. -/
theorem root_pow (d : ℕ) (hd : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    (c ^ (1 / ((d-1 : ℕ) : ℝ)))^(d-1) = c := by
  have hm : (0 : ℝ) < (d-1 : ℕ) := by exact_mod_cast (show 0 < d-1 by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc,
    show (1 / ((d-1 : ℕ) : ℝ)) * ((d-1 : ℕ) : ℝ) = 1 by field_simp,
    Real.rpow_one]

/-- Sum the local charges. The premise `split` is a price-subadditivity
    consequence, and `local_bound` comes from the layered geometric bound
    followed by interpolation. No spectral-price definition is assumed here. -/
theorem aggregate {ι : Type*} (s : Finset ι) (d : ℕ) (hd : 2 ≤ d)
    {P A S C : ℝ} (hc : 0 ≤ C) (p k : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hk : ∀ i ∈ s, 0 ≤ k i)
    (local_bound : ∀ i ∈ s, p i ^ d ≤ k i * C)
    (split : P ≤ A + ∑ i ∈ s, p i)
    (long : (d : ℝ) * A ≤ S - ∑ i ∈ s, k i) :
    (d : ℝ) * P ≤ S + (s.card : ℝ) * ((d-1 : ℕ) : ℝ) *
      C ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  let t := C ^ (1 / ((d-1 : ℕ) : ℝ))
  have ht : 0 ≤ t := Real.rpow_nonneg hc _
  have hroot : t^(d-1) = C := root_pow d hd hc
  have hclass : ∀ i ∈ s, (d : ℝ)*p i ≤ k i + ((d-1 : ℕ) : ℝ)*t := by
    intro i hi
    apply pay_class d hd (hp i hi) (hk i hi) ht
    rw [hroot]
    exact local_bound i hi
  have hs := sum_le_sum hclass
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hs
  have hn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm := mul_le_mul_of_nonneg_left split hn
  dsimp [t] at hs
  dsimp [t] at ht
  rw [mul_add] at hm
  linarith

/-- Specialization: at most d−1 possible first skipped levels, C=N S^(d−2). -/
theorem first_missing_deficit (d : ℕ) (hd : 2 ≤ d) {P A S N : ℝ}
    (hS : 0 ≤ S) (hN : 0 ≤ N)
    (p k : ℕ → ℝ)
    (hp : ∀ i ∈ range (d-1), 0 ≤ p i) (hk : ∀ i ∈ range (d-1), 0 ≤ k i)
    (local_bound : ∀ i ∈ range (d-1), p i ^ d ≤ k i * (N*S^(d-2)))
    (split : P ≤ A + ∑ i ∈ range (d-1), p i)
    (long : (d : ℝ) * A ≤ S - ∑ i ∈ range (d-1), k i) :
    (d : ℝ) * P ≤ S + (((d-1 : ℕ) : ℝ)^2) *
      (N * S^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  simpa only [card_range, pow_two] using
    aggregate (range (d-1)) d hd (mul_nonneg hN (pow_nonneg hS _)) p k hp hk
      local_bound split long

end FourierEndpoint.FirstSkip
