import WireQueryWeights
import WireDegreeGramMain

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral

variable {K J : Type} [Field K] {a n k : ℕ}

def flipBit (k : ℕ) (x : Bits a) : ZMod 2 := if wt x ≤ k then 0 else 1

def constBits (a : ℕ) (p : ZMod 2) : Bits a := fun _ => p

def light (k : ℕ) (x : Bits a) : Bits a := x + constBits a (flipBit k x)

theorem light_le (h : a ≤ 2*k) (x : Bits a) : wt (light k x) ≤ k := by
  unfold light flipBit
  split
  · change wt (x + 0) ≤ _
    rwa [add_zero]
  · change wt (x + 1) ≤ _
    have := wt_add_one x
    omega

theorem light_translate (k : ℕ) (x : Bits a) :
    light k x + constBits a (flipBit k x) = x := by
  ext i
  simp only [light,Pi.add_apply,add_assoc,constBits]
  rw [show ∀ z : ZMod 2, z+z=0 by decide,add_zero]

theorem walsh_sum_left (x y z : Bits a) :
    walshMatrix a K (x+y) z = walshMatrix a K x z * walshMatrix a K y z := by
  simp only [walshMatrix, Matrix.of_apply,Pi.add_apply, add_mul,sum_add_distrib]
  exact congrArg Units.val (neg_one_pow_val_add (K:=K) _ _)

theorem walsh_sum_right (x y z : Bits a) :
    walshMatrix a K x (y+z) = walshMatrix a K x y * walshMatrix a K x z := by
  simp only [walshMatrix, Matrix.of_apply,Pi.add_apply, mul_add,sum_add_distrib]
  exact congrArg Units.val (neg_one_pow_val_add (K:=K) _ _)

theorem walsh_light (k : ℕ) (x y : Bits a) :
    walshMatrix a K x y =
      walshMatrix a K (constBits a (flipBit k x)) y *
      walshMatrix a K (light k x) (constBits a (flipBit k y)) *
      walshMatrix a K (light k x) (light k y) := by
  calc
    _ = walshMatrix a K (light k x + constBits a (flipBit k x)) y := by
        rw [light_translate]
    _ = _ := by
        rw [walsh_sum_left]
        have he := walsh_sum_right (K:=K) (light k x) (light k y) (constBits a (flipBit k y))
        rw [light_translate] at he
        rw [he]
        ring

variable [Fintype J]

def shifted (k : ℕ) (L : Matrix (Bits a) J K)
    (p : ZMod 2) (z : Bits a → K) : Matrix (Bits a) J K :=
  Matrix.of fun x j => if flipBit k x = p then z x * L (light k x) j else 0

theorem shifted_nnz [DecidableEq K] (k : ℕ) (L : Matrix (Bits a) J K)
    (p : ZMod 2) (z : Bits a → K) (x : Bits a) :
    nnz (shifted k L p z x) ≤ nnz (L (light k x)) := by
  apply card_le_card
  intro j hj
  rw [mem_nz] at hj ⊢
  simp only [shifted,Matrix.of_apply] at hj
  split at hj
  · exact right_ne_zero_of_mul hj
  · contradiction

theorem shifted_mul (k : ℕ) (L : Matrix (Bits a) J K) (p : ZMod 2)
    (z : Bits a → K) (R : Matrix J (Bits a) K) (x b : Bits a) :
    (shifted k L p z * R) x b =
      if flipBit k x = p then z x * (L * R) (light k x) b else 0 := by
  by_cases h : flipBit k x = p
  · simp [Matrix.mul_apply, shifted,h,mul_sum,mul_assoc]
  · simp [Matrix.mul_apply, shifted,h]

abbrev Corner := ZMod 2 × ZMod 2

def leftRows (k : ℕ) (L : Matrix (Bits a) J K) (p : Corner) :=
  shifted k L p.1 (fun x => walshMatrix a K (light k x) (constBits a p.2))

def rightRows (k : ℕ) (L : Matrix (Bits a) J K) (p : Corner) :=
  shifted k L p.2 (fun y => walshMatrix a K (constBits a p.1) y)

def patch (k : ℕ) (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K) (p : Corner) :=
  (leftRows k L p * R) * Matrix.diagonal (subsetWeight a K) * (rightRows k L p * R).transpose

theorem patch_entry (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K)
    (h : a ≤ 2*k) (hs : ∀ x, wt x ≤ k → ∀ b, (L*R) x b = subsetMatrix a K x b)
    (x y : Bits a) (p : Corner) :
    patch k L R p x y =
      if (flipBit k x,flipBit k y) = p then walshMatrix a K x y else 0 := by
  rw [patch,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,leftRows,rightRows,shifted_mul,
    hs _ (light_le h _)]
  by_cases eq : (flipBit k x,flipBit k y) = p
  · subst p
    simp only [ite_true]
    rw [walsh_light k x y]
    have hg := congrFun (congrFun (subset_gram a K) (light k x)) (light k y)
    rw [Matrix.mul_apply] at hg
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply] at hg
    rw [← hg,mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  · rw [ite_eq_right eq]
    rcases not_and_or.mp (mt Prod.ext_iff.mpr eq) with he|he
    · simp [he]
    · simp [he]

theorem patch_sum (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K)
    (h : a ≤ 2*k) (hs : ∀ x, wt x ≤ k → ∀ b, (L*R) x b = subsetMatrix a K x b) :
    ∑ p, patch k L R p = walshMatrix a K := by
  ext x y
  simp only [Matrix.sum_apply,patch_entry L R h hs]
  rw [Fintype.sum_ite_eq]

end FourierEndpoint.WireNetwork.PartialMatch
