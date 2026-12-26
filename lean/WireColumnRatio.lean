import WireColumnProduct

namespace FourierEndpoint.WireNetwork.Marked

theorem scaled_amgm {x s a b n r p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ n)
    (h : x ^ 2 ≤ (s / p + a / q) * (q * b + p * (n - r))) :
    2 * x ≤ q / p * s + a + b + p / q * (n - r) := by
  let u := q / p * s + a
  let v := b + p / q * (n - r)
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := add_nonneg hb (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
  have e : (s / p + a / q) * (q * b + p * (n - r)) = u * v := by
    unfold u v
    field_simp
  rw [e] at h
  calc
    2 * x ≤ u + v := by
      apply le_of_sq_le_sq _ (add_nonneg hu hv)
      nlinarith [sq_nonneg (u - v)]
    _ = _ := by unfold u v; ring

variable {K I O J : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O] [Fintype J]

theorem direct_ratio (f : TensorPrice.{0,0} K ℝ 2) (cap : Cap f)
    (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hQ : ∀ j, nnz (Q.transpose j) ≠ 0 → p ≤ q * nnz (Q.transpose j)) :
    2 * f.value (D + Q * A) ≤ (q : ℝ) / p * entries D + entries A + entries Q +
      (p : ℝ) / q * ((Fintype.card O : ℝ) - Q.rank) :=
  scaled_amgm (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr Q.rank_le_card_height)
    (direct_product f cap D Q A hp hq hQ)

end FourierEndpoint.WireNetwork.Marked
