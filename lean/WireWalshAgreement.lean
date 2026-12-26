import WireWalshBent

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

variable {K : Type} [Field K] {k : ℕ}

def had (n : ℕ) (K : Type) [Field K] : Matrix (Cube n) (Cube n) K :=
  (signs n).map (Int.castRingHom K)

def phase (k : ℕ) (K : Type) [Field K] (x : Cube (k+k)) : K :=
  bent k x

theorem card_order (k : ℕ) : Fintype.card (Cube (k+k)) = 4^k := by
  rw [card_double,← pow_mul,mul_comm,pow_mul]
  rfl

theorem phase_ne_zero (x : Cube (k+k)) : phase k K x ≠ 0 := by
  rcases bent_unit x with h|h <;> simp [phase,h]

variable [DecidableEq K]

theorem phase_support (k : ℕ) : nnz (phase k K) = 4^k := by
  simp only [nnz,nz,phase_ne_zero,ne_eq,not_false_eq_true,filter_true,card_univ,card_order]

private theorem unit_indicator (h2 : (2:K) ≠ 0) {a b c : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    2 * (if (a:K) = b*c then 1 else 0) = 1 + b * (a * c) := by
  have h : (1:K) ≠ -1 := fun h => h2 (by linear_combination h)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    simp [h,Ne.symm h]

theorem phase_row (h2 : (2:K) ≠ 0) (x : Cube (k+k)) :
    2 * (univ.filter fun y => had _ K x y = phase k K x * phase k K y).card =
      4^k + 2^k := by
  have hs : ∑ y, 2 * (if had _ K x y = phase k K x * phase k K y then (1:ℤ) else 0) =
      ∑ y, (1 + bent k x * (signs (k+k) x y * bent k y)) :=
    sum_congr rfl fun y _ => unit_indicator h2 (signs_unit x y) (bent_unit x) (bent_unit y)
  rw [← mul_sum,sum_boole,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← mul_sum,bent_transform,card_order] at hs
  have h : bent k x * ((2:ℤ)^k * bent k x) = 2^k := by
    rcases bent_unit x with h|h <;> simp [h]
  rw [h] at hs
  exact_mod_cast hs

theorem phase_agreement (h2 : (2:K) ≠ 0) (k : ℕ) :
    2 * agreement (had (k+k) K) (phase k K) (phase k K) = 4^k * (4^k + 2^k) := by
  simp only [agreement,mul_sum,phase_row h2,sum_const,card_univ,card_order,smul_eq_mul]

theorem weighted_agreement (h2 : (2:K) ≠ 0) (u v : Cube (k+k) → K) :
    4 * agreement (had (k+k) K) u v ≤ (4^k + 2^k) * (nnz u + nnz v) := by
  have h := support_agreement h2 (signs_orthogonal _) (card_double k) (by positivity) u v
  rwa [card_order] at h

theorem max_agreement (h2 : (2:K) ≠ 0) (k : ℕ) :
    IsGreatest {a | ∃ u v, a = agreement (had (k+k) K) u v}
      ((4^k * (4^k + 2^k)) / 2) := by
  refine ⟨⟨phase k K, phase k K, ?_⟩, ?_⟩
  · rw [← phase_agreement h2 k]
    omega
  rintro _ ⟨u,v,rfl⟩
  have h := weighted_agreement h2 u v
  have cap (f : Cube (k+k) → K) : nnz f ≤ 4^k :=
    (card_le_univ (nz f)).trans_eq (card_order k)
  have b := h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (cap u) (cap v)))
  rw [← two_mul (4^k),mul_left_comm,mul_comm (_+_)] at b
  omega

end FourierEndpoint.WireNetwork.RankOne
