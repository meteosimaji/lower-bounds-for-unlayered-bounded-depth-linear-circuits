import WireSupport
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

variable {K T : Type} [Field K] [DecidableEq K]

private noncomputable def orient (a : K) : ℤ := by
  classical
  exact if a = 0 then 0 else if WellOrderingRel a (-a) then 1 else -1

private theorem orient_sq (a : K) :
    orient a ^ 2 = if a ≠ 0 then 1 else 0 := by
  unfold orient
  split_ifs <;> simp_all

private theorem orient_neg (h2 : (2:K) ≠ 0) (a : K) :
    orient (-a) = -orient a := by
  by_cases ha : a = 0
  · simp [ha,orient]
  have hne : a ≠ -a := by
    intro h
    have hh : (2:K) * a = 0 := by linear_combination h
    exact mul_ne_zero h2 ha hh
  rcases trichotomous (r := WellOrderingRel) a (-a) with h|h|h
  · simp [orient,ha,h,asymm h]
  · exact False.elim (hne h)
  · simp [orient,ha,h,asymm h]

private theorem orient_point (h2 : (2:K) ≠ 0) (u v : K) {w : ℤ} (hw : w = 1 ∨ w = -1) :
    4 * (if (w:K) = u*v then 1 else 0) ≤
      orient u ^ 2 + orient v⁻¹ ^ 2 + 2 * orient u * (w * orient v⁻¹) := by
  by_cases he : (w:K) = u*v
  · have hw' : (w:K) ≠ 0 := by rcases hw with rfl|rfl <;> simp
    have hv : v ≠ 0 := fun h => hw' (by rw [he,h,mul_zero])
    have hu : u = w * v⁻¹ := by rw [he,mul_assoc,mul_inv_cancel₀ hv,mul_one]
    rw [ite_eq_left he]
    have hsq := orient_sq v⁻¹
    rw [ite_eq_left (inv_ne_zero hv)] at hsq
    rcases hw with rfl|rfl
    · simp only [Int.cast_one,one_mul] at hu ⊢
      rw [hu]
      linear_combination -4 * hsq
    · simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul] at hu ⊢
      rw [hu,orient_neg h2]
      linear_combination -4 * hsq
  rw [ite_eq_right he]
  rcases hw with rfl|rfl
  · nlinarith [sq_nonneg (orient u + orient v⁻¹)]
  · nlinarith [sq_nonneg (orient u - orient v⁻¹)]

variable [Fintype T]

def agreement (M : Matrix T T K) (u v : T → K) : ℕ :=
  ∑ x, (univ.filter fun y => M x y = u x * v y).card

private theorem sum_orient (u : T → K) : ∑ x, orient (u x) ^ 2 = nnz u := by
  simp only [orient_sq, sum_boole, nnz, nz]

private theorem sum_orient_inv (v : T → K) : ∑ y, orient (v y)⁻¹ ^ 2 = nnz v := by
  simp only [orient_sq, ne_eq, inv_eq_zero, sum_boole, nnz, nz]

variable [DecidableEq T]

def OrthogonalSigns (W : Matrix T T ℤ) : Prop :=
  (∀ x y, W x y = 1 ∨ W x y = -1) ∧
  ∀ y z, ∑ x, W x y * W x z = if y = z then (Fintype.card T : ℤ) else 0

private theorem parseval {W : Matrix T T ℤ} (hW : OrthogonalSigns W) (g : T → ℤ) :
    (∑ x, (∑ y, W x y * g y)^2) = (Fintype.card T : ℤ) * ∑ y, g y ^ 2 := by
  have row (x : T) : (∑ y, W x y * g y)^2 =
      ∑ y, ∑ z, W x y * W x z * (g y * g z) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  simp_rw [row]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp_rw [← sum_mul, hW.2]
  simp [ite_mul,sq]

private theorem scaled_dot {W : Matrix T T ℤ} (hW : OrthogonalSigns W)
    (f g : T → ℤ) (l : ℤ) :
    2*l*(∑ x, f x * ∑ y, W x y * g y) ≤
      l^2 * (∑ x, f x ^ 2) + Fintype.card T * ∑ y, g y ^ 2 := by
  rw [← parseval hW, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  nlinarith only [sq_nonneg (l * f x - ∑ y, W x y * g y)]

theorem scaled_agreement (h2 : (2:K) ≠ 0) {W : Matrix T T ℤ}
    (hW : OrthogonalSigns W) (u v : T → K) (l : ℕ) :
    4*l*agreement (W.map (Int.castRingHom K)) u v ≤
      (l * Fintype.card T + l^2) * nnz u +
      (l * Fintype.card T + Fintype.card T) * nnz v := by
  let f := fun x => orient (u x)
  let g := fun y => orient (v y)⁻¹
  have h0 : 4 * (agreement (W.map (Int.castRingHom K)) u v : ℤ) ≤
      Fintype.card T * ((nnz u : ℤ) + nnz v) +
       2 * ∑ x, f x * ∑ y, W x y * g y := by
    have h := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
      (fun y _ => orient_point h2 (u x) (v y) (hW.1 x y)))
    simp only [← mul_sum,sum_boole,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      sum_orient_inv,sum_orient] at h
    simp only [f,g,agreement,Nat.cast_sum,Matrix.map_apply,Int.coe_castRingHom]
    simp_rw [mul_assoc (2:ℤ), ← mul_sum] at h
    rw [mul_add]
    exact h
  have h1 := scaled_dot hW f g l
  have hfu : ∑ x, f x ^ 2 = nnz u := sum_orient u
  have hgv : ∑ y, g y ^ 2 = nnz v := sum_orient_inv v
  rw [hfu,hgv] at h1
  apply Int.ofNat_le.mp
  push_cast
  linear_combination (l:ℤ) * h0 + h1

theorem support_agreement (h2 : (2:K) ≠ 0) {W : Matrix T T ℤ}
    (hW : OrthogonalSigns W) {l : ℕ} (hl : Fintype.card T = l^2) (hp : 0 < l)
    (u v : T → K) :
    4 * agreement (W.map (Int.castRingHom K)) u v ≤
      (Fintype.card T + l) * (nnz u + nnz v) := by
  have h := scaled_agreement h2 hW u v l
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [hl] at h ⊢
  convert h using 1 <;> ring

end FourierEndpoint.WireNetwork.RankOne
