import WireSkipSpread
import WireWeighted

/-! A normalized deletion potential that charges skip wires separately.
Each deletion pays according to two simultaneous degree caps. -/
namespace FourierEndpoint.WireNetwork
open Finset

variable {K I O V R : Type*} {d : ℕ}
  [CommRing K] [DecidableEq K] [Fintype I] [Fintype O]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Net

variable (G : Net K I O V d)

/-- Two normalized populations, counting only wires incident to an interior vertex. -/
def skipLoad (U : Finset V) (X Y : R) : R :=
  (G.inside U : R) / X + (G.skipInside U : R) / Y

/-- Maximum of all four normalized endpoint degrees. -/
def skipRelative (U : Finset V) (X Y : R) (p : V) : R :=
  max (max ((G.forward.degree U p : R) / X) ((G.backward.degree U p : R) / X))
      (max ((G.forward.skipDegree U p : R) / Y) ((G.backward.skipDegree U p : R) / Y))

theorem skipRelative_nonneg (U : Finset V) {X Y : R}
    (hX : 0 ≤ X) (p : V) : 0 ≤ G.skipRelative U X Y p := by
  unfold skipRelative
  exact (div_nonneg (Nat.cast_nonneg _) hX).trans
    ((le_max_left _ _).trans (le_max_left _ _))

theorem skipRelative_caps (U : Finset V) {X Y D : R} (hX : 0 < X) (hY : 0 < Y)
    {v : V} (hv : G.skipRelative U X Y v ≤ D) :
    (G.forward.degree U v : R) ≤ D*X ∧
    (G.backward.degree U v : R) ≤ D*X ∧
    (G.forward.skipDegree U v : R) ≤ D*Y ∧
    (G.backward.skipDegree U v : R) ≤ D*Y := by
  unfold skipRelative at hv
  exact ⟨
    (div_le_iff₀ hX).mp ((le_max_left _ _).trans ((le_max_left _ _).trans hv)),
    (div_le_iff₀ hX).mp ((le_max_right _ _).trans ((le_max_left _ _).trans hv)),
    (div_le_iff₀ hY).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hv)),
    (div_le_iff₀ hY).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hv))⟩

theorem skipLoad_le_two (U : Finset V) {X Y : R} (hX : 0 < X) (hY : 0 < Y)
    (hx : (G.inside U : R) ≤ X) (hy : (G.skipInside U : R) ≤ Y) :
    G.skipLoad U X Y ≤ 2 := by
  unfold skipLoad
  have h₁ : (G.inside U : R) / X ≤ 1 := (div_le_iff₀ hX).mpr (by simpa using hx)
  have h₂ : (G.skipInside U : R) / Y ≤ 1 := (div_le_iff₀ hY).mpr (by simpa using hy)
  linarith

variable [DecidableEq V]

/-- Each deletion removes all incident total and skip wire counts exactly once. -/
theorem skipLoad_erase {U : Finset V} {p : V} (hp : p ∈ U)
    {X Y : R} (hX : 0 < X) (hY : 0 < Y) :
    G.skipRelative U X Y p + G.skipLoad (U.erase p) X Y ≤ G.skipLoad U X Y := by
  have hi := G.inside_erase_degrees hp
  have hs := G.skipInside_erase hp
  have h₁ : 0 ≤ (G.forward.degree U p : R) / X := div_nonneg (Nat.cast_nonneg _) hX.le
  have h₂ : 0 ≤ (G.backward.degree U p : R) / X := div_nonneg (Nat.cast_nonneg _) hX.le
  have h₃ : 0 ≤ (G.forward.skipDegree U p : R) / Y := div_nonneg (Nat.cast_nonneg _) hY.le
  have h₄ : 0 ≤ (G.backward.skipDegree U p : R) / Y := div_nonneg (Nat.cast_nonneg _) hY.le
  have hmax : G.skipRelative U X Y p ≤
      (G.forward.degree U p : R) / X + (G.backward.degree U p : R) / X +
      ((G.forward.skipDegree U p : R) / Y + (G.backward.skipDegree U p : R) / Y) := by
    unfold skipRelative
    apply max_le
    · apply max_le <;> linarith
    · apply max_le <;> linarith
  simp only [skipLoad, hi, hs, Nat.cast_add, add_div]
  linarith

private theorem degree_zero_of_cast_lt_one {a : ℕ} (h : (a : R) < 1) : a = 0 := by
  by_contra hn
  have hpos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr hn
  have h' : (1 : R) ≤ (a : R) := by exact_mod_cast hpos
  linarith

omit [DecidableEq V] in
/-- If a nonzero normalized maximum exists, its total degree cap is at least
one. This also handles the case where the maximum is attained by a skip degree. -/
theorem one_le_skipRelative_mul {U : Finset V} {p : V} {X Y : R}
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < G.skipRelative U X Y p) :
    1 ≤ G.skipRelative U X Y p * X := by
  by_contra hq
  have hq' : G.skipRelative U X Y p * X < 1 := not_le.mp hq
  have caps := G.skipRelative_caps U hX hY (v := p) (D := G.skipRelative U X Y p) le_rfl
  have hf := degree_zero_of_cast_lt_one (caps.1.trans_lt hq')
  have hb := degree_zero_of_cast_lt_one (caps.2.1.trans_lt hq')
  have hfs : G.forward.skipDegree U p = 0 := by simp [Side.skipDegree, hf]
  have hbs : G.backward.skipDegree U p = 0 := by simp [Side.skipDegree, hb]
  simp [skipRelative, hf, hb, hfs, hbs] at hD

/-- Outer product charge for a vertex of maximum normalized degree. -/
theorem skip_piece_le {U : Finset V} {p : V} (hp : p ∈ U) (hd : 3 ≤ d)
    {X Y c : R} (hX : 0 < X) (hY : 0 < Y) (hc : 0 ≤ c)
    (hpow : ((d-2 : ℕ) : R)*Y*X^(d-2) ≤ c^(d-1))
    (highest : ∀ v ∈ U, G.skipRelative U X Y v ≤ G.skipRelative U X Y p)
    {ψ : Matrix O I K → R} (price : UnitPrice ψ (d-1)) :
    ψ (Matrix.vecMulVec (G.backward.loss U p) (G.forward.signal (U.erase p) p) +
       Matrix.vecMulVec (G.backward.adjacent.signal U p) (G.forward.loss (U.erase p) p)) ≤
      2*c*G.skipRelative U X Y p := by
  let D := G.skipRelative U X Y p
  have dn : 0 ≤ D := G.skipRelative_nonneg U hX.le p
  have front : ∀ v ∈ U, (G.forward.degree U v : R) ≤ D*X :=
    fun v hv => (G.skipRelative_caps U hX hY (highest v hv)).1
  have back : ∀ v ∈ U, (G.backward.degree U v : R) ≤ D*X :=
    fun v hv => (G.skipRelative_caps U hX hY (highest v hv)).2.1
  have frontSkip : ∀ v ∈ U, (G.forward.skipDegree U v : R) ≤ D*Y :=
    fun v hv => (G.skipRelative_caps U hX hY (highest v hv)).2.2.1
  have backSkip : ∀ v ∈ U, (G.backward.skipDegree U v : R) ≤ D*Y :=
    fun v hv => (G.skipRelative_caps U hX hY (highest v hv)).2.2.2
  have hpos : 0 < d-1 := by omega
  have areas :
      (nnz (G.backward.loss U p) : R) * nnz (G.forward.signal (U.erase p) p) ≤ (c*D)^(d-1) ∧
      (nnz (G.backward.adjacent.signal U p) : R) * nnz (G.forward.loss (U.erase p) p) ≤ (c*D)^(d-1) := by
    by_cases hD : D = 0
    · have allzero : ∀ v ∈ U, G.peak U v = 0 := by
        intro v hv
        have hf := front v hv
        have hb := back v hv
        rw [hD,zero_mul] at hf hb
        have hf' : G.forward.degree U v = 0 :=
          degree_zero_of_cast_lt_one (hf.trans_lt zero_lt_one)
        have hb' : G.backward.degree U v = 0 :=
          degree_zero_of_cast_lt_one (hb.trans_lt zero_lt_one)
        simp [peak, hf', hb']
      have hs := G.short_areas hp (fun v hv => by simp [allzero v hv,allzero p hp])
      rw [allzero p hp,zero_pow hpos.ne'] at hs
      simp only [hD,mul_zero,zero_pow hpos.ne']
      exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    · have dpos : 0 < D := lt_of_le_of_ne dn (Ne.symm hD)
      have q : 1 ≤ D*X := G.one_le_skipRelative_mul hX hY dpos
      have harea := G.short_areas_weighted hp hd q (mul_nonneg dn hY.le)
        front back frontSkip backSkip
      have hb : ((d-2 : ℕ) : R) * (D*Y) * (D*X)^(d-2) ≤ (c*D)^(d-1) := by
        calc
          _ = (D*D^(d-2)) * (((d-2 : ℕ) : R)*Y*X^(d-2)) := by rw [mul_pow]; ring
          _ = D^(d-1) * (((d-2 : ℕ) : R)*Y*X^(d-2)) := by
            rw [← pow_succ',show d-2+1=d-1 by omega]
          _ ≤ D^(d-1)*c^(d-1) := mul_le_mul_of_nonneg_left hpow (pow_nonneg dn _)
          _ = _ := by rw [mul_comm,←mul_pow]
      exact ⟨harea.1.trans hb,harea.2.trans hb⟩
  have ha := (pow_le_pow_iff_left₀ (price.pos _) (mul_nonneg hc dn) hpos.ne').mp
    ((price.outer (G.backward.loss U p) (G.forward.signal (U.erase p) p)).trans areas.1)
  have hb := (pow_le_pow_iff_left₀ (price.pos _) (mul_nonneg hc dn) hpos.ne').mp
    ((price.outer (G.backward.adjacent.signal U p) (G.forward.loss (U.erase p) p)).trans areas.2)
  exact (price.add _ _).trans ((add_le_add ha hb).trans_eq (by change c*D+c*D = 2*c*D; ring))

/-- Deletion with both populations normalized. The direct matrix is removed
from the residual because it is charged separately by the final theorem. -/
theorem short_inside_weighted (U : Finset V) (hd : 3 ≤ d)
    {X Y c : R} (hX : 0 < X) (hY : 0 < Y) (hc : 0 ≤ c)
    (hpow : ((d-2 : ℕ) : R)*Y*X^(d-2) ≤ c^(d-1))
    {ψ : Matrix O I K → R} (price : UnitPrice ψ (d-1)) :
    ψ (G.transfer U - G.adjacent.transfer U - G.direct) ≤ 2*c*G.skipLoad U X Y := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨p,hp,high⟩ := exists_max_image U (G.skipRelative U X Y) h
      have tail := ih _ (erase_ssubset hp)
      have head := G.skip_piece_le hp hd hX hY hc hpow high price
      have drop := G.skipLoad_erase hp hX hY
      rw [G.short_erase hp,add_sub_assoc]
      apply (price.add _ _).trans
      refine (add_le_add head tail).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left drop (by positivity)
    rw [not_nonempty_iff_eq_empty.mp h,G.transfer_empty,G.adjacent.transfer_empty]
    simp [adjacent,price.zero,skipLoad,skipInside,inside]

/-- The two initial normalized populations are at most one each. -/
theorem short_inside_price (U : Finset V) (hd : 3 ≤ d)
    {X Y c : R} (hX : 0 < X) (hY : 0 < Y)
    (hx : (G.inside U : R) ≤ X) (hy : (G.skipInside U : R) ≤ Y) (hc : 0 ≤ c)
    (hpow : ((d-2 : ℕ) : R)*Y*X^(d-2) ≤ c^(d-1))
    {ψ : Matrix O I K → R} (price : UnitPrice ψ (d-1)) :
    ψ (G.transfer U - G.adjacent.transfer U - G.direct) ≤ 4*c := by
  apply (G.short_inside_weighted U hd hX hY hc hpow price).trans
  calc
    _ ≤ 2*c*2 := mul_le_mul_of_nonneg_left (G.skipLoad_le_two U hX hY hx hy) (by positivity)
    _ = _ := by ring

/-- No interior skip wires means the short residual is zero-priced. -/
theorem short_inside_zero (U : Finset V) (hd : 3 ≤ d) (hzero : G.skipInside U = 0)
    {ψ : Matrix O I K → R} (price : UnitPrice ψ (d-1)) :
    ψ (G.transfer U - G.adjacent.transfer U - G.direct) = 0 := by
  apply le_antisymm _ (price.pos _)
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨p,hp⟩ := h
      let Q : R := (G.inside U : R)+1
      have hQ : 1 ≤ Q := by
        dsimp [Q]
        have hn : (0:R) ≤ (G.inside U : R) := Nat.cast_nonneg _
        linarith
      have hcap (v : V) (hv : v ∈ U) :
          G.forward.degree U v ≤ G.inside U ∧ G.backward.degree U v ≤ G.inside U := by
        have he := G.inside_erase_degrees hv
        omega
      have hfront : ∀ v ∈ U, (G.forward.degree U v : R) ≤ Q := by
        intro v hv
        have h' : (G.forward.degree U v : R) ≤ (G.inside U : R) := by exact_mod_cast (hcap v hv).1
        exact h'.trans (by dsimp [Q]; linarith)
      have hback : ∀ v ∈ U, (G.backward.degree U v : R) ≤ Q := by
        intro v hv
        have h' : (G.backward.degree U v : R) ≤ (G.inside U : R) := by exact_mod_cast (hcap v hv).2
        exact h'.trans (by dsimp [Q]; linarith)
      have hskip (v : V) (hv : v ∈ U) :
          G.forward.skipDegree U v = 0 ∧ G.backward.skipDegree U v = 0 := by
        have he := G.skipInside_erase hv
        omega
      have hfs : ∀ v ∈ U, (G.forward.skipDegree U v : R) ≤ 0 := by
        intro v hv
        simp [(hskip v hv).1]
      have hbs : ∀ v ∈ U, (G.backward.skipDegree U v : R) ≤ 0 := by
        intro v hv
        simp [(hskip v hv).2]
      have hs := G.short_areas_weighted hp hd hQ (le_refl (0:R)) hfront hback hfs hbs
      simp only [mul_zero,zero_mul] at hs
      have hpos : 0 < d-1 := by omega
      have ha : ψ (Matrix.vecMulVec (G.backward.loss U p) (G.forward.signal (U.erase p) p)) ≤ (0:R) := by
        apply (pow_le_pow_iff_left₀ (price.pos _) le_rfl hpos.ne').mp
        rw [zero_pow hpos.ne']
        exact (price.outer _ _).trans hs.1
      have hb : ψ (Matrix.vecMulVec (G.backward.adjacent.signal U p) (G.forward.loss (U.erase p) p)) ≤ (0:R) := by
        apply (pow_le_pow_iff_left₀ (price.pos _) le_rfl hpos.ne').mp
        rw [zero_pow hpos.ne']
        exact (price.outer _ _).trans hs.2
      have hz : G.skipInside (U.erase p) = 0 := by have he := G.skipInside_erase hp; omega
      have ht := ih _ (erase_ssubset hp) hz
      rw [G.short_erase hp,add_sub_assoc]
      have hh : ψ (Matrix.vecMulVec (G.backward.loss U p) (G.forward.signal (U.erase p) p) +
          Matrix.vecMulVec (G.backward.adjacent.signal U p) (G.forward.loss (U.erase p) p)) ≤ 0 :=
        (price.add _ _).trans (by linarith)
      exact (price.add _ _).trans (by linarith)
    rw [not_nonempty_iff_eq_empty.mp h,G.transfer_empty,G.adjacent.transfer_empty]
    simp [adjacent,price.zero]

end Net
end FourierEndpoint.WireNetwork
