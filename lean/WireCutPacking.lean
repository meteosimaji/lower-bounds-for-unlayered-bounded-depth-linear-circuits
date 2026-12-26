import WireProfileBound
import WireRelayPrice

open Finset

namespace FourierEndpoint.WireNetwork

theorem packet_product {T B : Finset ℕ} (sub : B ⊆ T) (c : ℕ → ℝ) (S : ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hA : (∑ i ∈ T \ B, c i) ≤ S)
    (hB : ∀ i ∈ B, (∑ a ∈ T \ B, c a) + c i ≤ S) :
    ∏ i ∈ T, c i ≤ (B.card : ℝ)^B.card * (S / T.card)^T.card := by
  rcases T.eq_empty_or_nonempty with h | ht
  · subst T
    simp [show B = ∅ from subset_empty.mp sub]
  let f := fun i => if i ∈ B then c i / (B.card : ℝ) else c i
  have hf : ∀ i ∈ T, 0 ≤ f i := by
    intro i _
    unfold f
    split
    · exact div_nonneg (hc i) (Nat.cast_nonneg _)
    · exact hc i
  have ha : ∀ i ∈ T \ B, f i = c i := by
    intro i hi
    exact ite_eq_right (mem_sdiff.mp hi).2
  have hb : ∀ i ∈ B, f i = c i / (B.card : ℝ) := fun i hi => ite_eq_left hi
  have hsum : ∑ i ∈ T, f i ≤ S := by
    rw [← sum_sdiff sub, sum_congr rfl ha, sum_congr rfl hb, ← sum_div]
    rcases B.eq_empty_or_nonempty with he | hn
    · rw [show ∑ i ∈ B, c i = 0 by rw [he,sum_empty], zero_div, add_zero]
      exact hA
    · have bpos : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hn
      have e := sum_le_sum (s := B) hB
      rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at e
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ bpos]
      linarith
  have hp : ∏ i ∈ T, c i = (B.card : ℝ)^B.card * ∏ i ∈ T, f i := by
    rw [← prod_sdiff sub, ← prod_sdiff sub (f := f), prod_congr rfl ha, prod_congr rfl hb,
      prod_div_distrib, prod_const]
    rcases B.eq_empty_or_nonempty with he | hn
    · simp [he]
    have bpos : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hn
    field_simp
  have tpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  have hg := Real.geom_mean_le_arith_mean T (fun _ => 1) f (by intros; exact zero_le_one)
    (by simpa using tpos) hf
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hg
  have nonneg := prod_nonneg hf
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg nonneg _)
    (hg.trans (div_le_div_of_nonneg_right hsum tpos.le)) T.card
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonneg, inv_mul_cancel₀ tpos.ne', Real.rpow_one] at hh
  exact hh

namespace Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

theorem disjoint_cuts (U : Finset V) (A : Finset ℕ) (i : ℕ) (hi : i ∉ A)
    (h : ∀ e : PadEdge I O V, G.padWeight U e ≠ 0 → ∀ a ∈ A,
      G.padStart e.1 ≤ a → a < G.padEnd e.2 → G.padEnd e.2 = G.padStart e.1 + 1) :
    (∑ a ∈ A, G.cutCount U a) + G.cutCount U i ≤ G.wires U := by
  rw [← G.labelCount_eq U]
  simp only [cutCount, card_filter]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hw : G.padWeight U e ≠ 0
  · simp only [ne_eq] at hw ⊢
    simp only [hw,not_false_eq_true,true_and,ite_true]
    by_cases he : G.padEnd e.2 = G.padStart e.1 + 1
    · have eqv (a : ℕ) : G.padStart e.1 ≤ a ∧ a < G.padEnd e.2 ↔ a = G.padStart e.1 := by omega
      simp only [eqv]
      rw [sum_ite_eq' A (G.padStart e.1) (fun _ => (1:ℕ))]
      split_ifs <;> first | omega | grind
    · have zero (a : ℕ) (ha : a ∈ A) :
          ¬ (G.padStart e.1 ≤ a ∧ a < G.padEnd e.2) := fun z => he (h e hw a ha z.1 z.2)
      rw [sum_eq_zero (fun a ha => ite_eq_right (zero a ha))]
      split <;> omega
  · simp [hw]

end Net

end FourierEndpoint.WireNetwork
