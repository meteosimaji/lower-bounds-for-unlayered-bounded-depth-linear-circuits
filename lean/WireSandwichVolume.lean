import WireSandwich

namespace FourierEndpoint.WireNetwork

open Finset Marked

theorem prod_nat_mean_bound {α : Type} (T : Finset α) (f : α → ℕ) {b : ℕ}
    (ht : 0 < T.card) (hb : ∑ t ∈ T, f t ≤ b) :
    ∏ t ∈ T, (f t : ℝ) ≤ ((b:ℝ) / T.card)^T.card := by
  have hT : (0 : ℝ) < T.card := Nat.cast_pos.mpr ht
  have hf (i : α) (_ : i ∈ T) : (0 : ℝ) ≤ f i := Nat.cast_nonneg _
  have hg := Real.geom_mean_le_arith_mean T (fun _ => 1) (fun i => (f i : ℝ))
    (by intros; exact zero_le_one) (by simpa using hT) hf
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hg
  have nonneg := prod_nonneg hf
  have hs : ∑ t ∈ T, (f t : ℝ) ≤ b := by exact_mod_cast hb
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg nonneg _)
    (hg.trans (div_le_div_of_nonneg_right hs hT.le)) T.card
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonneg, inv_mul_cancel₀ hT.ne', Real.rpow_one] at hh
  exact hh

namespace Net

variable {K I O J L V W : Type} [Field K] {d e : ℕ}
    [Fintype I] [Fintype O] [DecidableEq K] (G : Net K I O V d)

omit [DecidableEq K] in
theorem skipCost_two_zero (U : Finset V) (h k : Fin (d-1)) (hne : k ≠ h)
    (hh : G.skipCost U h = 0) (hk : G.skipCost U k = 0) :
    ∑ j, G.skipCost U j ≤ (d-3) * min (Fintype.card I) (Fintype.card O) := by
  let m := min (Fintype.card I) (Fintype.card O)
  have hmem : k ∈ (univ.erase h) := mem_erase.mpr ⟨hne,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ h), hh, zero_add, ← add_sum_erase _ _ hmem, hk, zero_add]
  refine le_trans (b := ∑ _ ∈ (univ.erase h).erase k, m)
    (sum_le_sum fun _ _ => min_le_left _ _) ?_
  rw [sum_const, card_erase_of_mem hmem, card_erase_of_mem (mem_univ h), card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.sub_sub, Nat.sub_sub]

theorem two_cut_volume [DecidableEq V] (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    (U : Finset V) (h k : Fin (d-1)) (hne : k ≠ h)
    (hh : G.skipCost U h = 0) (hk : G.skipCost U k = 0)
    (s : ℕ) (hs : G.wires U ≤ s + G.outWires U h) :
    p.value (G.transfer U) ^ d ≤ (G.outWires U h : ℝ) *
      ((↑(s + (d-3) * min (Fintype.card I) (Fintype.card O)) : ℝ) / ↑(d-1))^(d-1) := by
  have hd : 2 ≤ d := by have := h.isLt; omega
  have hadj : G.adjusted U (some h) = G.outWires U h := by simp [adjusted,hh]
  have hcard : (univ.erase (some h)).card = d-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Fintype.card_fin]
    omega
  have hsum := G.adjusted_sum U
  rw [← add_sum_erase _ _ (mem_univ (some h)), hadj] at hsum
  have bound : (∑ j ∈ univ.erase (some h), G.adjusted U j) ≤
      s + (d-3) * min (Fintype.card I) (Fintype.card O) := by
    have := G.skipCost_two_zero U h k hne hh hk
    omega
  have hp := prod_nat_mean_bound _ _ (by omega) bound
  rw [hcard] at hp
  refine (G.price_adjusted_volume hd p cap U).trans ?_
  rw [← mul_prod_erase _ _ (mem_univ (some h)),hadj]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

variable [Fintype W] [Fintype V] [Fintype J] [Fintype L]

theorem price_sandwich (F : Net K L J W e) (B : Matrix I J K)
    (p : TensorPrice.{0,0} K ℝ (e+(1+d))) (cap : Cap p) :
    p.value (G.transfer univ * B * F.transfer univ) ^ (e+d+1) ≤ (entries B : ℝ) *
      ((↑(G.wires univ + F.wires univ +
        (e+d-2) * min (Fintype.card L) (Fintype.card O)) : ℝ) / ↑(e+d))^(e+d) := by
  classical
  have he := F.depth
  have hd := G.depth
  let h : Fin (e+(1+d)-1) := ⟨e-1, by omega⟩
  let k : Fin (e+(1+d)-1) := ⟨e, by omega⟩
  have hne : k ≠ h := by
    intro eq
    have : e = e-1 := congrArg Fin.val eq
    omega
  have hh : (G.sandwich F B).skipCost univ h = 0 := by
    rw [sandwich, skipCost, series_skip_rank _ _ _ _ _ rfl, Nat.min_zero]
  have hk : (G.sandwich F B).skipCost univ k = 0 := by
    rw [skipCost, sandwich_second_skip _ _ _ _ _ rfl, Matrix.rank_zero, Nat.min_zero]
  have hs : (G.sandwich F B).wires univ ≤
      G.wires univ + F.wires univ + (G.sandwich F B).outWires univ h := by
    rw [G.sandwich_outWires F B h rfl,add_right_comm]
    exact G.sandwich_wires F B
  have hp := (G.sandwich F B).two_cut_volume p cap univ h k hne hh hk _ hs
  rw [G.sandwich_transfer, G.sandwich_outWires F B h rfl, show e+(1+d)-1 = e+d by omega,
    show e+(1+d)-3 = e+d-2 by omega] at hp
  rw [show e+d+1 = e+(1+d) by omega]
  exact hp

theorem price_middle (B : Matrix I I K)
    (p : TensorPrice.{0,0} K ℝ (d+(1+d))) (cap : Cap p) :
    p.value (G.transfer univ * B * (G.transfer univ).transpose) ^ (2*d+1) ≤ (entries B : ℝ) *
      ((↑(G.wires univ + (d-1) * Fintype.card O) : ℝ) / d)^(2*d) := by
  have hd := G.depth
  have hp := G.price_sandwich G.reversed B p cap
  rw [reversed_transfer, reversed_wires, min_self, ← two_mul d, ← two_mul (G.wires univ),
    show 2*d-2 = 2*(d-1) by omega, mul_assoc, ← mul_add, Nat.cast_mul, Nat.cast_mul] at hp
  rwa [Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hp

end Net

end FourierEndpoint.WireNetwork
