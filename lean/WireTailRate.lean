import WireTailArithmetic

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral LocalBlock Marked
open OrbitCover (DegreeLift identity_lift indicator_lift)

variable {K J : Type} [Field K] [Fintype J] [DecidableEq K] {a k n r t : ℕ}
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}

theorem tail_degree_image {φ : K →* K} (hl : DegreeLift φ r)
    (hm : ∀ x y, φ ((Q*A) x y) = table n k K x y)
    (start : 24 ≤ t) (eq : a = 160*t) (ha : a ≤ n) (h : 80*t ≤ k)
    (hk : k ≤ n) (space : 99*t ≤ n-k) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      Real.sqrt (2*(3*((a:ℝ)+1))^3) * (mean Q * mean A.transpose)^r := by
  have raw := tail_image (w:=24*t) (h:=52*t) (z:=3/2) (y:=1/6) hl Q A hm ha hk h
    (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num)
  let N := (2:ℝ)^a
  let H := (3*((a:ℝ)+1))^3
  let D := mean Q * mean A.transpose
  let F := ((1+1/6)^a / ((1:ℝ)/6)^(24*t))^2
  let G := (2:ℝ)^a + (3+3/2)^a / (3^(n-k)*((3:ℝ)/2)^(52*t))
  change N^(Real.sqrt 5-1) ≤ H * max F (G * D^(2*r)) at raw
  have high : N^(Real.sqrt 5-1) ≤ H * (G * D^(2*r)) := by
    rcases le_total F (G * D^(2*r)) with low|strong
    · rwa [max_eq_right low] at raw
    rw [max_eq_left strong] at raw
    exact ((tail_center start eq).not_ge raw).elim
  have np : 0 < N := by unfold N; positivity
  have hp : 0 ≤ H := by unfold H; positivity
  have dp : 0 ≤ D := by unfold D mean; positivity
  have ep : G ≤ 2*N := tail_exterior eq space
  apply le_of_sq_le_sq _ (by unfold mean; positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm r 2]
  apply le_of_mul_le_mul_left _ np
  change N * (N^((Real.sqrt 5-2)/2))^2 ≤ N*(2*H*D^(2*r))
  have scale : N * (N^((Real.sqrt 5-2)/2))^2 = N^(Real.sqrt 5-1) := by
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_one N]
    rw [← Real.rpow_mul np.le,← Real.rpow_add np,← Real.rpow_mul np.le]
    congr 1
    push_cast
    ring
  rw [scale]
  exact high.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ep (by positivity : 0 ≤ D^(2*r))) hp).trans_eq (by ring))

theorem tail_degree_rate (hm : Q*A = table n k K)
    (start : 24 ≤ t) (eq : a = 160*t) (ha : a ≤ n) (h : 80*t ≤ k)
    (hk : k ≤ n) (space : 99*t ≤ n-k) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      Real.sqrt (2*(3*((a:ℝ)+1))^3) * (mean Q * mean A.transpose) := by
  simpa only [pow_one] using tail_degree_image (Q:=Q) (A:=A) (identity_lift K)
    (fun x y => congrFun (congrFun hm x) y) start eq ha h hk space

theorem tail_indicator_rate {p : ℕ} [Fintype K] [ExpChar K p]
    (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    (hm : ∀ x y, (Q*A) x y ≠ 0 ↔ aligns x y)
    (start : 24 ≤ t) (eq : a = 160*t) (ha : a ≤ n) (h : 80*t ≤ k)
    (hk : k ≤ n) (space : 99*t ≤ n-k) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      Real.sqrt (2*(3*((a:ℝ)+1))^3) * (mean Q * mean A.transpose)^(r*(p-1)) := by
  apply tail_degree_image (indicator_lift hp hc) _ start eq ha h hk space
  intro x y
  change (if (Q*A) x y = 0 then (0:K) else 1) = _
  have he := hm x y
  unfold aligns at he
  simp only [table,Matrix.of_apply,← he,Ne,ite_not]

end FourierEndpoint.WireNetwork.PartialMatch
