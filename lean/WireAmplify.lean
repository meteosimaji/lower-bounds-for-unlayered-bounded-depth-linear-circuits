import WireTensor
import WireMean

/-! A multiplicative matrix bound turns the normalized elimination
argument into a sharp inequality on the product of the layer counts.
No matrix-specific or spectral lower bound is assumed in the network. -/
namespace FourierEndpoint.WireNetwork

open Finset

universe u v w

variable {K R : Type*} [CommRing K] [DecidableEq K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] {d : ℕ}

/-- The outer-product estimate must hold at all finite dimensions.
Only the lower direction of multiplicativity is used. -/
structure TensorPrice (K R : Type*) [CommRing K] [DecidableEq K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ) where
  value {I : Type u} {O : Type v} [Fintype I] [Fintype O] : Matrix O I K → R
  unit {I : Type u} {O : Type v} [Fintype I] [Fintype O] :
    UnitPrice (value (I := I) (O := O)) d
  lower {I J : Type u} {O P : Type v} [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    (A : Matrix O I K) (B : Matrix P J K) :
    value A * value B ≤ value (Matrix.kronecker A B)

namespace Net

variable {I J : Type u} {O P : Type v} {V W : Type w}
  [Fintype I] [Fintype O] [Fintype J] [Fintype P]
  (G : Net K I O V d) (H : Net K J P W d)

def volume (U : Finset V) : ℕ := ∏ k ∈ range d, G.layer U k

theorem volume_tensor (U : Finset V) (T : Finset W) :
    (G.tensor H).volume (G.pairs H U T) ≤ G.volume U * H.volume T := by
  unfold volume
  rw [← prod_mul_distrib]
  exact prod_le_prod (fun k _ => G.layer_tensor H U T k)

variable [DecidableEq V] [DecidableEq W]

/-- Add n copies of G to the accumulator H. The constant d is paid
once for the entire product. -/
theorem price_power (p : TensorPrice K R d) (hg : G.Layered) (hh : H.Layered)
    (U : Finset V) (T : Finset W) (n : ℕ)
    {c : R} (hc : 0 ≤ c) (bound : (H.volume T : R) * (G.volume U : R)^n ≤ c^d) :
    p.value (H.transfer T) * p.value (G.transfer U)^n ≤ c * d := by
  induction n generalizing J P W with
  | zero =>
    rw [pow_zero,mul_one]
    apply H.product_bound hh T hc _ p.unit
    simpa only [volume,pow_zero,mul_one,Nat.cast_prod] using bound
  | succ n ih =>
    have b : ((H.tensor G).volume (H.pairs G T U) : R) * (G.volume U : R)^n ≤ c^d := by
      rw [pow_succ',← mul_assoc] at bound
      apply le_trans _ bound
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (H.volume_tensor G T U)
    have next := ih (H.tensor G) (H.tensor_layered G hh) (H.pairs G T U) b
    rw [H.transfer_tensor G hh hg T U] at next
    rw [pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (p.lower _ _) (pow_nonneg (p.unit.pos _) _)).trans next

variable [Archimedean R]

/-- Take d*(k+1) copies so that the bound involves no extracted roots. -/
theorem price_volume (p : TensorPrice K R d) (hg : G.Layered) (U : Finset V) :
    p.value (G.transfer U)^d ≤ (G.volume U : R) := by
  apply remove_power_loss (c := (d : R)) (Nat.cast_nonneg _)
  intro k
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos G.depth (Nat.succ_pos k)).ne'
  rw [← pow_mul,hn,pow_succ']
  apply G.price_power G p hg hg U U n (pow_nonneg (Nat.cast_nonneg _) _)
  rw [← pow_succ',← pow_mul,Nat.mul_comm _ d,hn]

/-- AM-GM converts the product estimate into a leading constant of d. -/
theorem price_layered (p : TensorPrice K R d) (hg : G.Layered) (U : Finset V) :
    (d : R) * p.value (G.transfer U) ≤ (G.wires U : R) := by
  have hd : (0 : R) < d := Nat.cast_pos.mpr G.depth
  have le := G.price_volume p hg U
  rw [volume,Nat.cast_prod] at le
  have bound := le.trans
    (product_le_mean_pow (fun k => (G.layer U k : R)) (fun _ => Nat.cast_nonneg _) d)
  rw [← Nat.cast_sum,G.layers_sum] at bound
  have estimate := (pow_le_pow_iff_left₀ (p.unit.pos _)
    (div_nonneg (Nat.cast_nonneg _) hd.le) G.depth.ne').mp bound
  rw [mul_comm]
  exact ((le_div_iff₀ hd).mp estimate).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))

/-- Allow arbitrary skips. The contribution from short paths is controlled
by an outer-product bound at depth d-1 and a rank interpolation inequality.
There is no extra premise about the matrix of full-length paths. -/
theorem price_general [Nontrivial K] (hd : 2 ≤ d) (p : TensorPrice K R d)
    (U : Finset V) {ψ : Matrix O I K → R} (q : UnitPrice ψ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : R) * ψ M ^ (d-1)) :
    ∃ e : R, 0 ≤ e ∧ e^d ≤ (Fintype.card O : R) * (2 * (G.wires U : R))^(d-1) ∧
      (d : R) * p.value (G.transfer U) ≤ (G.wires U : R) + (d : R) * e :=
  G.transfer_layered U hd (p.unit.priced G.depth) (q.priced (by omega))
    p.unit.pos q.pos interpolate (G.adjacent.price_layered p G.isLayered_adjacent U)

/-- A sufficient size condition stated entirely with integer powers.
This eliminates both the error witness and any occurrence of the wire
count from the right side of the lower bound. -/
theorem price_deficit [Nontrivial K] (hd : 2 ≤ d) (p : TensorPrice K R d)
    (U : Finset V) {ψ : Matrix O I K → R} (q : UnitPrice ψ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : R) * ψ M ^ (d-1))
    {δ : R} (pos : 0 ≤ δ)
    (large : (Fintype.card O : R) * (2 * (d : R))^(d-1) ≤
      δ^d * p.value (G.transfer U)) :
    (d : R) * (1-δ) * p.value (G.transfer U) ≤ (G.wires U : R) := by
  let a := p.value (G.transfer U)
  have ha : 0 ≤ a := p.unit.pos _
  have dn : 0 ≤ (d : R) := Nat.cast_nonneg _
  by_cases high : (d : R) * a ≤ (G.wires U : R)
  · exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (sub_le_self 1 pos) dn).trans (mul_one _).le) ha).trans high
  obtain ⟨e,he,hpow,hprice⟩ := G.price_general hd p U q interpolate
  have error : e ≤ δ * a := by
    apply (pow_le_pow_iff_left₀ he (mul_nonneg pos ha) G.depth.ne').mp
    refine hpow.trans ?_
    calc
      _ ≤ (Fintype.card O : R) * (2 * ((d : R) * a))^(d-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (le_of_not_ge high) (by norm_num)) _) (Nat.cast_nonneg _)
      _ = (Fintype.card O : R) * (2 * (d : R))^(d-1) * a^(d-1) := by
        rw [← mul_assoc (2 : R),mul_pow,← mul_assoc]
      _ ≤ δ^d * a * a^(d-1) := mul_le_mul_of_nonneg_right large (pow_nonneg ha _)
      _ = (δ * a)^d := by
        rw [mul_assoc,← pow_succ',Nat.sub_add_cancel G.depth,mul_pow]
  change (d : R) * (1-δ) * a ≤ _
  change (d : R) * a ≤ (G.wires U : R) + (d : R) * e at hprice
  linarith only [hprice,mul_le_mul_of_nonneg_left error dn]

end Net
end FourierEndpoint.WireNetwork
