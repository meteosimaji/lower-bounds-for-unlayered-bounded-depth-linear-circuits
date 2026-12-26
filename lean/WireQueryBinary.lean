import WireQueryGram
import WireBinaryGram

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open BinaryPhase Spectral

variable {K J : Type} [Field K] {a k : ℕ} {c : K}

def turn (c : K) (p : ZMod 2) := if p = 0 then c else c⁻¹

theorem turn_turn (c : K) (p q : ZMod 2) :
    turn (turn c p) q = if p = q then c else c⁻¹ := by
  have cases₂ (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases cases₂ p with rfl | rfl <;> rcases cases₂ q with rfl | rfl <;> simp [turn]

theorem bit_turn (hc : c ≠ 0) (x y p : ZMod 2) :
    seed c x y = seed c p y * seed (turn c p) (x+p) y := by
  have he (z : K) (i j : ZMod 2) :
      seed z i j = (if i = 0 ∨ j = 0 then 1 else z) := by
    have cases₂ (w : ZMod 2) : w = 0 ∨ w = 1 := by revert w; decide
    rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
      simp <;> rfl
  simp only [he, turn]
  have cases₂ (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
  rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;>
    rcases cases₂ p with rfl | rfl <;> simp [show (1:ZMod 2)+1=0 by decide,hc]

private theorem seed_swap (c : K) (x y : ZMod 2) : seed c x y = seed c y x := by
  have cases₂ (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
  rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;> rfl

theorem power_light (hc : c ≠ 0) (k : ℕ) (x y : Bits a) :
    power c a x y =
      power c a (constBits a (flipBit k x)) y *
      power (turn c (flipBit k x)) a (light k x) (constBits a (flipBit k y)) *
      power (turn (turn c (flipBit k x)) (flipBit k y)) a (light k x) (light k y) := by
  have hr : turn c (flipBit k x) ≠ 0 := by unfold turn; split <;> simp [hc]
  simp only [power,Matrix.of_apply,← prod_mul_distrib,light,Pi.add_apply,constBits]
  apply prod_congr rfl
  intro i _
  rw [bit_turn hc (x i) (y i) (flipBit k x), mul_assoc]
  congr 1
  rw [seed_swap _ _ (y i), bit_turn hr _ _ (flipBit k y), seed_swap _ (flipBit k y),
    seed_swap _ (y i + flipBit k y)]

variable [Fintype J]

def binaryLeft (c : K) (k : ℕ) (L : Matrix (Bits a) J K) (p : Corner) :=
  shifted k L p.1 (fun x => power (turn c p.1) a (light k x) (constBits a p.2))

def binaryRight (c : K) (k : ℕ) (L : Matrix (Bits a) J K) (p : Corner) :=
  shifted k L p.2 (fun y => power c a (constBits a p.1) y)

def binaryPatch (c : K) (k : ℕ) (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K) (p : Corner) :=
  (binaryLeft c k L p * R) * Matrix.diagonal (weights a (turn (turn c p.1) p.2)) *
    (binaryRight c k L p * R).transpose

theorem binaryPatch_entry (hc : c ≠ 0) (L : Matrix (Bits a) J K)
    (R : Matrix J (Bits a) K) (h : a ≤ 2*k)
    (hs : ∀ x, wt x ≤ k → ∀ b, (L*R) x b = subsetMatrix a K x b)
    (x y : Bits a) (p : Corner) :
    binaryPatch c k L R p x y =
      if (flipBit k x, flipBit k y) = p then power c a x y else 0 := by
  rw [binaryPatch,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,binaryLeft,binaryRight,shifted_mul,
    hs _ (light_le h _)]
  by_cases eq : (flipBit k x, flipBit k y) = p
  · subst p
    simp only [ite_true]
    rw [power_light hc k x y]
    have hg := congrFun (congrFun (subset_gram_power a (turn (turn c (flipBit k x)) (flipBit k y)))
      (light k x)) (light k y)
    rw [Matrix.mul_apply] at hg
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at hg
    rw [← hg,mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  · rw [ite_eq_right eq]
    rcases not_and_or.mp (mt Prod.ext_iff.mpr eq) with he | he
    · simp [he]
    · simp [he]

theorem binaryPatch_sum (hc : c ≠ 0) (L : Matrix (Bits a) J K)
    (R : Matrix J (Bits a) K) (h : a ≤ 2*k)
    (hs : ∀ x, wt x ≤ k → ∀ b, (L*R) x b = subsetMatrix a K x b) :
    ∑ p, binaryPatch c k L R p = power c a := by
  ext x y
  simp only [Matrix.sum_apply,binaryPatch_entry hc L R h hs]
  rw [Fintype.sum_ite_eq]

end FourierEndpoint.WireNetwork.PartialMatch
