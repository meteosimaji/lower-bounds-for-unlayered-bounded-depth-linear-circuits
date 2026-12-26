import WireQueryMean
import WireLocalCross

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral LocalBlock Marked

variable {K J : Type} [Field K] [Fintype J] [DecidableEq K] {a k n r : ℕ}
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}

private theorem normalized (hk : k ≤ n)
    (h : (3:ℝ)^(n-k) * (((2:ℝ)^a)^exponent 3)^3 *
      ((Fintype.card (Bits n):ℝ) * Fintype.card (Query n k))^(2*r) ≤
      4 * ((3:ℝ)^(n-k)*2^a + 4^a) * ((2:ℝ)^a)^2 *
        ((entries Q:ℝ) * entries A.transpose)^(2*r)) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      2 * Real.sqrt (1+(2:ℝ)^a/3^(n-k)) * (mean Q * mean A.transpose)^r := by
  let N := (2:ℝ)^a
  let B := (3:ℝ)^(n-k)
  have hn : 0 < N := by unfold N; positivity
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < (Fintype.card (Query n k):ℝ) := by
    rw [query_count]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  have hd : 0 < (Fintype.card (Bits n):ℝ) := by positivity
  let C := (Fintype.card (Bits n):ℝ) * Fintype.card (Query n k)
  let D := (entries Q:ℝ) * entries A.transpose
  have hc' : 0 < C := mul_pos hd hc
  have he : mean Q * mean A.transpose = D/C := div_mul_div_comm _ _ _ _
  rw [he]
  apply le_of_sq_le_sq _ (by unfold D; positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm r 2,div_pow]
  apply le_of_mul_le_mul_left _ (show 0 < B * N^3 * C^(2*r) by positivity)
  have hx : (N ^ exponent 3)^3 = N^3 * (N^((Real.sqrt 5-2)/2))^2 := by
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
      ← Real.rpow_natCast, ← Real.rpow_add hn]
    congr 1
    norm_num [exponent]
    ring
  calc
    _ = B * (N ^ exponent 3)^3 * C^(2*r) := by rw [hx]; unfold N; ring
    _ ≤ 4 * (B*N + N^2) * N^2 * D^(2*r) := by
      have eq : N^2 = 4^a := by unfold N; rw [← pow_mul,mul_comm,pow_mul]; norm_num
      rw [show B*N + N^2 = B*N + 4^a by rw [eq]]
      exact h
    _ = _ := by
      change _ = B * N^3 * C^(2*r) * (2^2 * (1 + N / B) * (D^(2*r) / C^(2*r)))
      field_simp
      ring

theorem tree_degree_rate (hm : Q*A = table n k K)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      2 * Real.sqrt (1+(2:ℝ)^a/3^(n-k)) * (mean Q * mean A.transpose) := by
  simpa only [pow_one] using normalized (r:=1) (Q:=Q) (A:=A) (a:=a)
    hk (tree_mean hm ha hk h)

theorem tree_indicator_rate {p : ℕ} [Fintype K] [ExpChar K p]
    (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    (hm : ∀ x y, (Q*A) x y ≠ 0 ↔ aligns x y)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      2 * Real.sqrt (1+(2:ℝ)^a/3^(n-k)) * (mean Q * mean A.transpose)^(r*(p-1)) :=
  normalized hk (tree_support_mean hp hc hm ha hk h)

end FourierEndpoint.WireNetwork.PartialMatch
