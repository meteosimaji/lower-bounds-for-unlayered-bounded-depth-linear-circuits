import WireGrowth

/-! Normalize every degree by the initial population of its layer.
The convention 0/0 = 0 is harmless since the degree must then vanish. -/
namespace FourierEndpoint.WireNetwork

open Finset

variable {K I O V R : Type*} {d : ℕ} [CommRing K] [DecidableEq K]
  [Fintype I] [Fintype O] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The outer-product bound without integer rounding. -/
structure UnitPrice (φ : Matrix O I K → R) (d : ℕ) : Prop where
  pos : ∀ M, 0 ≤ φ M
  zero : φ 0 = 0
  add : ∀ A B, φ (A+B) ≤ φ A + φ B
  outer : ∀ (x : O → K) (y : I → K), φ (Matrix.vecMulVec x y)^d ≤
    (nnz x : R) * nnz y

theorem UnitPrice.priced {φ : Matrix O I K → R} (ok : UnitPrice φ d) (hd : 0 < d) :
    Priced φ (rootBound d) where
  zero := ok.zero.le
  add := ok.add
  outer col row b area := by
    apply (pow_le_pow_iff_left₀ (ok.pos _) (Nat.cast_nonneg _) hd.ne').mp
    apply (ok.outer col row).trans
    rw [← Nat.cast_mul,← Nat.cast_pow]
    exact Nat.cast_le.mpr area

namespace Net

variable (G : Net K I O V d)

def load (U : Finset V) (w : ℕ → R) : R :=
  ∑ k ∈ range d, (G.layer U k : R) / w k

def relative (U : Finset V) (w : ℕ → R) (p : V) : R :=
  max ((G.forward.degree U p : R) / w (G.forward.level p - 1))
    ((G.backward.degree U p : R) / w (G.forward.level p))

theorem load_le (W : Finset V) :
    G.load W (fun i => (G.layer W i : R)) ≤ (d : R) := by
  refine (sum_le_sum (s := range d) (fun i _ => div_self_le_one (G.layer W i : R))).trans ?_
  simp

theorem relative_pos (U : Finset V) (w : ℕ → R) (pos : ∀ k, 0 ≤ w k) (p : V) :
    0 ≤ G.relative U w p :=
  (div_nonneg (Nat.cast_nonneg _) (pos _)).trans (le_max_left _ _)

variable [DecidableEq V]

theorem load_erase (H : G.Layered) {U : Finset V} {p : V} (hp : p ∈ U)
    (w : ℕ → R) (pos : ∀ k, 0 ≤ w k) :
    G.relative U w p + G.load (U.erase p) w ≤ G.load U w := by
  have inLayer : G.forward.level p - 1 ∈ range d :=
    mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (G.below p))
  have outLayer : G.forward.level p ∈ range d := mem_range.mpr (G.below p)
  have value : G.load U w = ((G.forward.degree U p : R) / w (G.forward.level p - 1) +
      (G.backward.degree U p : R) / w (G.forward.level p)) + G.load (U.erase p) w := by
    unfold load
    simp_rw [G.layer_erase H hp,Nat.cast_add,add_div]
    simp only [apply_ite Nat.cast, Nat.cast_zero, ite_div, zero_div]
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,
      ite_eq_left inLayer,ite_eq_left outLayer]
  rw [value]
  apply add_le_add_left
  exact max_le (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (pos _)))
    (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (pos _)))

private theorem clear_denominator {a b : ℕ} {D : R}
    (cap : a ≤ b) (norm : (a : R) / b ≤ D) : (a : R) ≤ D * b := by
  by_cases z : b = 0
  · have za : a = 0 := by omega
    simp [z,za]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))).mp norm

/-- A maximum normalized degree bounds the price of a single deletion,
with c any upper bound on the geometric mean of the original layer sizes. -/
theorem piece_le (H : G.Layered) {U W : Finset V} (sub : U ⊆ W) {p : V} (hp : p ∈ U)
    (highest : ∀ v ∈ U, G.relative U (fun k => (G.layer W k : R)) v ≤
      G.relative U (fun k => (G.layer W k : R)) p)
    {c : R} (hc : 0 ≤ c) (prod : ∏ k ∈ range d, (G.layer W k : R) ≤ c^d)
    {φ : Matrix O I K → R} (price : UnitPrice φ d) :
    φ (Matrix.vecMulVec (G.backward.signal U p) (G.forward.signal (U.erase p) p)) ≤
      c * G.relative U (fun k => (G.layer W k : R)) p := by
  let w := fun k => (G.layer W k : R)
  let D := G.relative U w p
  have pos : ∀ k, 0 ≤ w k := fun _ => Nat.cast_nonneg _
  have dn : 0 ≤ D := G.relative_pos U w pos p
  let rate := fun k => D * w k
  have front : ∀ v ∈ U, (G.forward.degree U v : R) ≤ rate (G.forward.level v - 1) := by
    intro v hv
    exact clear_denominator ((G.degree_le_layer H hv).1.trans (G.layer_mono sub _))
      ((le_max_left _ _).trans (highest v hv))
  have back : ∀ v ∈ U, (G.backward.degree U v : R) ≤ rate (G.forward.level v) := by
    intro v hv
    exact clear_denominator ((G.degree_le_layer H hv).2.trans (G.layer_mono sub _))
      ((le_max_right _ _).trans (highest v hv))
  apply (pow_le_pow_iff_left₀ (price.pos _) (mul_nonneg hc dn) G.depth.ne').mp
  refine (price.outer _ _).trans
    ((G.weighted_area H hp rate (fun i => mul_nonneg dn (pos i)) front back).trans ?_)
  change (∏ i ∈ range d, D * w i) ≤ (c * D)^d
  rw [prod_mul_distrib,prod_const,card_range,mul_comm c,mul_pow]
  exact mul_le_mul_of_nonneg_left prod (pow_nonneg dn _)

theorem weighted_le (H : G.Layered) {U W : Finset V} (sub : U ⊆ W)
    {c : R} (hc : 0 ≤ c) (prod : ∏ k ∈ range d, (G.layer W k : R) ≤ c^d)
    {φ : Matrix O I K → R} (price : UnitPrice φ d) :
    φ (G.transfer U) ≤ c * G.load U (fun k => (G.layer W k : R)) := by
  let w := fun k => (G.layer W k : R)
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨p,hp,high⟩ := exists_max_image U (G.relative U w) h
      have tail := ih _ (erase_ssubset hp) ((erase_subset p U).trans sub)
      have head := G.piece_le H sub hp high hc prod price
      have loss := G.load_erase H hp w (fun _ => Nat.cast_nonneg _)
      rw [G.transfer_erase hp]
      apply (price.add _ _).trans
      refine (add_le_add head tail).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left loss hc
    rw [not_nonempty_iff_eq_empty.mp h,G.transfer_empty,H.nodirect,price.zero]
    simp [load,layer]

theorem product_bound (H : G.Layered) (U : Finset V)
    {c : R} (hc : 0 ≤ c) (prod : ∏ k ∈ range d, (G.layer U k : R) ≤ c^d)
    {φ : Matrix O I K → R} (price : UnitPrice φ d) :
    φ (G.transfer U) ≤ c * d :=
  (G.weighted_le H (Subset.refl U) hc prod price).trans
    (mul_le_mul_of_nonneg_left (G.load_le U) hc)

end Net
end FourierEndpoint.WireNetwork
