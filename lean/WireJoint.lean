import WireCutBudget

open Finset

namespace FourierEndpoint.WireNetwork

theorem amgm_class {d j : ℕ} (hd : 3 ≤ d) (hj : j ∈ range (d-1)) (c : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i) {P k R t u v z : ℝ} (hp : 0 ≤ P) (hk : 0 ≤ k) (hr : 0 ≤ R)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (prod : z^d ≤ t^(d-2)*u*v)
    (h : P^d ≤ R * ((∏ i ∈ (range (d-1)).erase j, c i) * k)) :
    (d:ℝ)*(z*P) ≤ t*(∑ i ∈ (range (d-1)).erase j, c i) + u*k + v*R := by
  have hj' := mem_range.mp hj
  let f (i : ℕ) := if i = d-1 then v*R else if i = j then u*k else t*c i
  have hf (i : ℕ) : 0 ≤ f i := by
    have := hc i
    unfold f
    split_ifs <;> positivity
  have eq (i : ℕ) (hi : i ∈ (range (d-1)).erase j) : f i = t*c i := by
    have := mem_erase.mp hi
    have := mem_range.mp this.2
    simp [f,show i ≠ d-1 by omega, (mem_erase.mp hi).1]
  have he := product_le_mean_pow f hf d
  have ep : ∏ i ∈ range d, f i = (∏ i ∈ (range (d-1)).erase j, t*c i) * (u*k) * (v*R) := by
    calc
      _ = (∏ i ∈ range (d-1), f i) * f (d-1) := by
        rw [← prod_range_succ, show d-1+1 = d by omega]
      _ = _ := by
        rw [← prod_erase_mul _ _ hj, prod_congr rfl eq]
        simp [f,ne_of_lt hj']
  have es : ∑ i ∈ range d, f i = t*(∑ i ∈ (range (d-1)).erase j, c i) + u*k + v*R := by
    calc
      _ = (∑ i ∈ range (d-1), f i) + f (d-1) := by
        rw [← sum_range_succ, show d-1+1 = d by omega]
      _ = _ := by
        rw [← sum_erase_add _ _ hj,sum_congr rfl eq,← mul_sum]
        simp [f,ne_of_lt hj']
  have hp' : (z*P)^d ≤ ∏ i ∈ range d, f i := by
    rw [mul_pow]
    apply (mul_le_mul prod h (pow_nonneg hp _) (by positivity)).trans
    rw [ep,prod_mul_distrib,prod_const,card_erase_of_mem hj,card_range,show d-1-1=d-2 by omega]
    exact le_of_eq (by ring)
  have pos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have est := (pow_le_pow_iff_left₀ (mul_nonneg hz hp) (div_nonneg
    (sum_nonneg fun i _ => hf i) pos.le) (by omega : d ≠ 0)).mp (hp'.trans he)
  rw [mul_comm,← es]
  exact (le_div_iff₀ pos).mp est

theorem pay_largest {d i : ℕ} (hi : i ∈ range d) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)
    {P z : ℝ} (hp : 0 ≤ P) (hz : 0 ≤ z) (h : P^d ≤ ∏ k ∈ range d, s k) :
    (d:ℝ)*(z*P) ≤ (∑ k ∈ range d, s k) - (1-z^d)*s i := by
  let f (k : ℕ) := if k = i then z^d*s i else s k
  have hf (k : ℕ) : 0 ≤ f k := by
    unfold f
    split
    · exact mul_nonneg (pow_nonneg hz d) (hs _)
    exact hs k
  have eq (k : ℕ) (hk : k ∈ (range d).erase i) : f k = s k :=
    ite_eq_right (mem_erase.mp hk).1
  have hp' : (z*P)^d ≤ ∏ k ∈ range d, f k := by
    rw [mul_pow, ← prod_erase_mul _ f hi, prod_congr rfl eq,show f i = z^d*s i by simp [f]]
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hz d)).trans
    rw [← prod_erase_mul _ s hi]
    exact le_of_eq (by ring)
  have hh : ∑ k ∈ range d, f k = (∑ k ∈ range d, s k) - (1-z^d)*s i := by
    rw [← sum_erase_add _ f hi, sum_congr rfl eq, ← sum_erase_add _ s hi,
      show f i = z^d*s i by simp [f]]
    ring
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp hi)
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have est := (pow_le_pow_iff_left₀ (mul_nonneg hz hp)
    (div_nonneg (sum_nonneg fun i _ => hf i) pos.le) hd.ne').mp
    (hp'.trans (product_le_mean_pow f hf d))
  rw [mul_comm,← hh]
  exact (le_div_iff₀ pos).mp est

end FourierEndpoint.WireNetwork
