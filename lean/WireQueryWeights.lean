import WireQueries

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

variable {a n k : ℕ}

theorem bits_card (a : ℕ) : Fintype.card (Bits a) = 2^a := by
  simp [Bits,ZMod.card]

theorem wt_add_one (x : Bits a) : wt (x+1) + wt x = a := by
  have eq : ones (x+1) = (ones x)ᶜ := by
    ext i
    simp [ones,show ∀ y : ZMod 2, y+1 ≠ 0 ↔ y = 0 by decide]
  rw [wt,wt,eq,card_compl,Fintype.card_fin]
  exact Nat.sub_add_cancel (card_finset_fin_le _)

theorem five_sum (a : ℕ) : ∑ b : Bits a, 4 ^ (a - wt b) = (5:ℕ)^a := by
  let v (x : ZMod 2) : ℕ := if x = 0 then 4 else 1
  have he (b : Bits a) : 4 ^ (a - wt b) = ∏ i, v (b i) := by
    have eq : univ.filter (fun i => b i = 0) = (ones b)ᶜ := by
      ext i
      simp [ones]
    unfold v
    rw [← prod_filter,prod_const,eq,card_compl,Fintype.card_fin]
    rfl
  have hs : ∑ x, v x = 5 := by
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide]
    simp [v]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin a => ZMod 2) (fun _ x => v x)]
  simp [hs]

theorem allowance_budget (a n k : ℕ) (ha : a ≤ n) (hk : k ≤ n) :
    4^(n-k) * ∑ b : Bits a, 4 ^ allowance n k b ≤ 4^(n-k) * 2^a + 5^a := by
  have he (b : Bits a) : 4^(n-k) * 4^allowance n k b ≤
      4^(n-k) + 4^(a-wt b) := by
    unfold allowance
    rw [← pow_add]
    by_cases h : k - (n-a) - wt b = 0
    · rw [h,add_zero]
      exact Nat.le_add_right _ _
    · rw [show n-k+(k-(n-a)-wt b) = a-wt b by omega]
      exact Nat.le_add_left _ _
  have h := sum_le_sum (s:=univ) (fun b _ => he b)
  rwa [← mul_sum,sum_add_distrib,five_sum,sum_const,card_univ,bits_card,smul_eq_mul,
    mul_comm (2^a)] at h

theorem moment_bound {K J : Type} [Field K] [DecidableEq K] [Fintype J]
    {u : ℕ} (A : Matrix J (Bits a) K) (ha : a ≤ n) (hk : k ≤ n)
    (hu : ∀ b, nnz (A.transpose b) ≤ 2^allowance n k b * u) :
    4^(n-k) * (∑ b, nnz (A.transpose b)^2) ≤ (4^(n-k) * 2^a + 5^a) * u^2 := by
  have le (b) : nnz (A.transpose b)^2 ≤ 4^allowance n k b * u^2 := by
    refine (Nat.pow_le_pow_left (hu b) 2).trans_eq ?_
    rw [mul_pow,← pow_mul,mul_comm (allowance ..),pow_mul]
    rfl
  have h := sum_le_sum (s:=univ) (fun b _ => le b)
  rw [← sum_mul] at h
  exact (Nat.mul_le_mul_left _ h).trans
    ((Nat.mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (allowance_budget a n k ha hk)))

end FourierEndpoint.WireNetwork.PartialMatch
