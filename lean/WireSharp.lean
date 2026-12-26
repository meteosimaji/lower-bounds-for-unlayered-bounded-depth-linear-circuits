import WireResolution
import WireMarkedMain
import WirePaths
import Mathlib.Analysis.MeanInequalities

open Finset

namespace FourierEndpoint.WireNetwork

open Marked

theorem price_of_volume {α : Type*} [Fintype α] {d : ℕ} (hd : 0 < d)
    (ha : Fintype.card α = d) {p : ℝ} (hp : 0 ≤ p) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (bound : p^d ≤ ∏ a, f a) :
    (d:ℝ)*p ≤ ∑ a, f a := by
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hm := Real.geom_mean_le_arith_mean univ (fun _ => 1) f (by intros; exact zero_le_one)
    (by simpa [ha] using pos) (fun i _ => hf i)
  simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul,card_univ,ha] at hm
  rw [mul_comm,← le_div_iff₀ pos]
  exact (Real.pow_rpow_inv_natCast hp hd.ne').symm.le.trans
    ((Real.rpow_le_rpow (pow_nonneg hp d) bound (by positivity)).trans hm)

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] [DecidableEq V]

namespace Net

variable (G : Net K I O V d)

noncomputable def adjusted (U : Finset V) : Option (Fin (d-1)) → ℕ
  | none => G.sourceWires U
  | some h => G.outWires U h + G.skipCost U h

omit [DecidableEq V] in
theorem adjusted_sum (U : Finset V) :
    ∑ j, G.adjusted U j = G.wires U + ∑ h, G.skipCost U h := by
  rw [Fintype.sum_option]
  simp only [adjusted,sum_add_distrib,← add_assoc,G.wire_budget]

omit [DecidableEq V] in
theorem adjusted_prod (U : Finset V) :
    ∏ j, G.adjusted U j = G.sourceWires U *
      ∏ h, (G.outWires U h + G.skipCost U h) := by
  rw [Fintype.prod_option]
  rfl

theorem price_adjusted_volume (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d)
    (cap : Cap p) (U : Finset V) :
    p.value (G.transfer U) ^ d ≤ ∏ j, (G.adjusted U j : ℝ) := by
  have main := sharp hd p cap
    (fun t : ↥(tags ((G.withTags U).transfer U)) => t.val)
    (fun t => coeff ((G.withTags U).transfer U) t.val)
    (G.sourceWires U) (fun h => G.outWires U h + G.skipCost U h)
    (G.transfer_tag_pos U) (G.transfer_mass U) (G.level_resolution U)
  rw [coeff_sum,G.withTags_transfer] at main
  rw [Fintype.prod_option]
  exact main

theorem price_rank_error (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d)
    (cap : Cap p) (U : Finset V) :
    (d:ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) + ∑ h, (G.skipCost U h : ℝ) := by
  have card : Fintype.card (Option (Fin (d-1))) = d := by
    rw [Fintype.card_option,Fintype.card_fin]; omega
  have h := price_of_volume G.depth card (p.unit.pos _) (fun j => (G.adjusted U j : ℝ))
    (fun _ => Nat.cast_nonneg _) (G.price_adjusted_volume hd p cap U)
  rwa [← Nat.cast_sum,G.adjusted_sum,Nat.cast_add,Nat.cast_sum] at h

theorem price_endpoint (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d)
    (cap : Cap p) (U : Finset V) :
    (d:ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((d:ℝ)-1) * ↑(min (Fintype.card I) (Fintype.card O)) := by
  refine (G.price_rank_error hd p cap U).trans (add_le_add le_rfl ?_)
  have le : ∑ h, (G.skipCost U h : ℝ) ≤
      ∑ _ : Fin (d-1), (↑(min (Fintype.card I) (Fintype.card O)) : ℝ) :=
    sum_le_sum fun _ _ => Nat.cast_le.mpr (min_le_left _ _)
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one] at le

end Net

namespace Unleveled

theorem price_endpoint (G : Unleveled K I O V) [Fintype V] (hd : 2 ≤ d)
    (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p) (h : G.DepthAtMost d)
    {M : Matrix O I K} (hm : G.Computes M) :
    (d:ℝ) * p.value M ≤ (G.wires : ℝ) +
      ((d:ℝ)-1) * ↑(min (Fintype.card I) (Fintype.card O)) := by
  rw [← G.normalize_transfer h hm]
  exact ((G.normalize h).price_endpoint hd p cap univ).trans
    (add_le_add (Nat.cast_le.mpr (G.normalize_wires h)) le_rfl)

end Unleveled

end FourierEndpoint.WireNetwork
