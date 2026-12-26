import WireGraphCopy
import OAI.LinearAlgebra.FiniteFourier.RectangleWidth
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

variable {K X Z C : Type} [Field K]

def tau (w : ℝ) := (1 + w + Real.sqrt (1 + w ^ 2)) / 2

def alpha (w : ℝ) := tau w / (1 + w)

theorem alpha_pos {w : ℝ} (hw : 0 ≤ w) : 0 < alpha w := by
  unfold alpha tau
  positivity

theorem alpha_le {w : ℝ} (hw : 0 ≤ w) : alpha w ≤ 1 := by
  have h : Real.sqrt (1 + w ^ 2) ≤ 1 + w := by
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by linarith⟩
  refine (div_le_one (by positivity : 0 < 1 + w)).mpr ?_
  unfold tau
  linarith

theorem square_alpha : alpha 1 = (2 + Real.sqrt 2) / 4 := by
  norm_num [alpha, tau]
  ring

theorem site_dist {w : ℝ} (hw : 0 ≤ w) :
    let u := rectangleSites 1 w
    dist (u 2) (u 0) = 1 ∧ dist (u 1) (u 0) = w ∧
    dist (u 2) (u 1) = Real.sqrt (1 + w ^ 2) ∧ dist (u 2) (u 3) = w ∧
    dist (u 0) (u 3) = Real.sqrt (1 + w ^ 2) := by
  intro u
  have ds (a b c d : ℝ) :
      dist (WithLp.toLp 2 ![a, b] : Plane) (WithLp.toLp 2 ![c, d] : Plane) =
        Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
    simp [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]
  have hw' : w / 2 - -w / 2 = w := by ring
  have hw'' : -w / 2 - w / 2 = -w := by ring
  norm_num [u, rectangleSites, ds, hw', hw'', Real.sqrt_sq hw, add_comm]

def wireSites : Fin 2 ↪ Fin 4 := ⟨![2, 3], by decide⟩

def starSites : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], by decide⟩

variable (P : SpectralPlacementPrices K Plane)

theorem mask_price {r : ℕ} (σ : Fin r ↪ Fin 4) (S : Finset (Fin 4))
    (hs : ∀ i, i ∈ S ↔ ∃ j, σ j = i) (A : Type) [Fintype A] (u : Fin 4 → Plane) :
    P.price (Raw.maskDiagonal K S A) u = P.price (Raw.diagonal (Fin r) K A) (u ∘ σ) := by
  rw [P.group]
  exact placed_price_class_eq P u (Raw.ofRaw_group_diagonal_eq_mask σ S hs A).symm

theorem channel_price (C : Type) [Fintype C] {w : ℝ} (hw : 0 ≤ w) :
    P.price (channel K C) (rectangleSites 1 w) = w * Real.logb 2 (Fintype.card C) := by
  rw [channel, mask_price P wireSites {2, 3} (by decide), placed_diagonal_log_card, P.wire]
  exact congrArg (· * Real.logb 2 (Fintype.card C)) (site_dist hw).2.2.2.1

theorem star_price (hP : FourierPlaneLaws P) (A : Type) [Fintype A] {w : ℝ} (hw : 0 ≤ w) :
    P.price (Raw.maskDiagonal K triangle A) (rectangleSites 1 w) =
      tau w * Real.logb 2 (Fintype.card A) := by
  let u := rectangleSites 1 w
  have eq : u ∘ starSites = ![u 0, u 2, u 3] := by
    funext i
    fin_cases i <;> rfl
  change P.price _ u = _
  rw [mask_price P starSites triangle (by decide), eq, triangle_label_price P hP.flat]
  obtain ⟨h₁, _, _, h₂, h₃⟩ := site_dist hw
  unfold u tau
  rw [dist_comm _ (rectangleSites 1 w 2), h₁, h₂, h₃]
  ring

variable [Fintype X] [Fintype Z] [Fintype C]

theorem channel_ne [Nonempty C] : (channel K C).coeff ≠ 0 := by
  intro h
  let c := Classical.arbitrary C
  have e := channel_value (K := K) (fun _ _ => c)
  rw [h, ite_eq_left rfl] at e
  exact zero_ne_one e

theorem star_upper [Nonempty Z] [Nonempty C] (M : Matrix X Z K) (hM : M ≠ 0)
    (color : X → Z → C) (hc : Induced M color) {w : ℝ} (hw : 0 ≤ w) :
    P.price (stars M) (rectangleSites 1 w) ≤
      rectanglePrice (fourierPhasePrice P) M 1 w +
      w * Real.logb 2 (Fintype.card C) + (1 + w - tau w) * Real.logb 2 (Fintype.card Z) := by
  let u := rectangleSites 1 w
  have step := (placed_price_mono P u (stars_restrict M)).trans (copy_cost M P u)
  have base := placed_price_mono P u (colored_restricts M color hc)
  rw [placed_price_mul P _ _ _ (phaseRaw_coeff_ne_zero.mpr hM) channel_ne] at base
  obtain ⟨h₁, h₂, h₃, _, _⟩ := site_dist hw
  have eq : (dist (u 2) (u 0) + dist (u 1) (u 0) - dist (u 2) (u 1)) / 2 =
      1 + w - tau w := by
    unfold u tau
    rw [h₁, h₂, h₃]
    ring
  rw [eq] at step
  unfold u at base
  rw [channel_price P _ hw] at base
  exact step.trans (add_le_add_left base _)

end

end FourierEndpoint.WireNetwork.WeightedGraph
