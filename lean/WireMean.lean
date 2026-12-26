import WireCost
import Mathlib.Algebra.Order.Archimedean.Defs

/-! Two scalar estimates shared by the layer and tensor arguments. -/
namespace FourierEndpoint.WireNetwork

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The product is at most the power of the arithmetic mean, including
the empty product with the convention 0 / 0 = 0. -/
theorem product_le_mean_pow (f : ℕ → R) (hf : ∀ k, 0 ≤ f k) (n : ℕ) :
    ∏ k ∈ range n, f k ≤ ((∑ k ∈ range n, f k) / n)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,sum_range_succ,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right ih (hf n)).trans ?_
    let S := ∑ k ∈ range n, f k
    let x := S / (n : R)
    let y := (S + f n) / ((n : R) + 1)
    have hs : 0 ≤ S := sum_nonneg (fun i _ => hf i)
    have hx : 0 ≤ x := div_nonneg hs (Nat.cast_nonneg n)
    have hy : 0 ≤ y := div_nonneg (add_nonneg hs (hf n)) (by positivity)
    have tx : (n : R) * x = S := by
      by_cases zero : n = 0
      · simp [x,S,zero]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr zero)
    have ty : ((n : R)+1) * y = S + f n := mul_div_cancel₀ _ (by positivity)
    have step := power_tangent n x y hx hy
    rw [ty,← tx,pow_succ x] at step
    change x^n * f n ≤ y^(n+1)
    linear_combination step

/-- A fixed multiplicative loss in all positive powers can be removed.
Only this step needs the Archimedean property. -/
theorem remove_power_loss [Archimedean R] {a b c : R} (hb : 0 ≤ b)
    (all : ∀ n : ℕ, a^(n+1) ≤ b^(n+1) * c) : a ≤ b := by
  by_contra! lt
  have ha : 0 < a := lt_of_le_of_lt hb lt
  obtain ⟨n,large⟩ := exists_nat_gt (b * c / (a-b))
  rw [div_lt_iff₀ (sub_pos.mpr lt)] at large
  rcases hb.eq_or_lt with zero | pos
  · exact ha.not_ge (by simpa [← zero] using all 0)
  have step := power_tangent n b a pos.le ha.le
  have result : ((n : R)+1) * a ≤ b * c + n * b := by
    apply le_of_mul_le_mul_right _ (pow_pos pos n)
    refine step.trans ?_
    apply (add_le_add_left (all n) _).trans
    rw [pow_succ b]
    exact le_of_eq (by ring)
  linarith

end FourierEndpoint.WireNetwork
