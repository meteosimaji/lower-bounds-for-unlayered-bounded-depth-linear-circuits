import WireQueryBinary
import WireQueryTree

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open BinaryPhase Spectral Marked

variable {K J : Type} [Field K] [Fintype J] {a k t : ℕ} {c : K}

def keepRows (k : ℕ) (L : Matrix (Bits a) J K) (p : ZMod 2) :=
  shifted k L p (fun _ => 1)

def scaleRows (c : K) (L : Matrix (Bits a) J K) (p : ZMod 2) :=
  Matrix.of fun y j => power c a (constBits a p) y * L y j

def half (c : K) (k : ℕ) (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K) (p : ZMod 2) :=
  (keepRows k L p * R) * Matrix.diagonal (weights a (turn c p)) *
    (scaleRows c L p * R).transpose

theorem power_fold (hc : c ≠ 0) (k : ℕ) (x y : Bits a) :
    power c a x y = power c a (constBits a (flipBit k x)) y *
      power (turn c (flipBit k x)) a (light k x) y := by
  simp only [power,Matrix.of_apply,← prod_mul_distrib,light,Pi.add_apply,constBits]
  exact prod_congr rfl fun i _ => bit_turn hc _ _ _

theorem half_sum (hc : c ≠ 0) (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K)
    (h : a ≤ 2*k) (hs : ∀ x b, (L*R) x b =
      if wt b ≤ k then subsetMatrix a K x b else 0) :
    ∑ p, half c k L R p = power c a := by
  have eq (p : ZMod 2) (y b : Bits a) : (scaleRows c L p * R) y b =
      power c a (constBits a p) y * (L*R) y b := by
    simp only [scaleRows,Matrix.mul_apply,Matrix.of_apply,mul_sum,mul_assoc]
  ext x y
  rw [Matrix.sum_apply, sum_eq_single_of_mem (flipBit k x) (mem_univ _)]
  · rw [half, Matrix.mul_apply, power_fold hc k x y]
    have hg := congrFun (congrFun (subset_gram_power a (turn c (flipBit k x)))
      (light k x)) y
    rw [Matrix.mul_apply] at hg
    rw [← hg, mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,keepRows,shifted_mul,ite_true,eq,hs]
    by_cases hb : wt b ≤ k
    · rw [ite_eq_left hb,ite_eq_left hb]
      ring
    have hn : ¬ ∀ i, b i = 0 ∨ light k x i ≠ 0 := by
      intro hh
      have sub : ones b ⊆ ones (light k x) :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, (hh i).resolve_left (mem_filter.mp hi).2⟩
      exact hb ((card_le_card sub).trans (light_le h x))
    simp [hb,subsetMatrix,hn]
  · intro p _ hp
    rw [half,Matrix.mul_apply]
    simp [Matrix.mul_diagonal,keepRows,shifted_mul,hp.symm]

variable [DecidableEq K]

theorem keep_sum (k : ℕ) (L : Matrix (Bits a) J K) (ht : ∀ x, nnz (L x) ≤ t) :
    (∑ p, entries (keepRows k L p)) ≤ 2^a*t := by
  unfold entries
  rw [sum_comm]
  refine le_trans (b:=∑ _ : Bits a, t) (sum_le_sum ?_) ?_
  · intro x _
    rw [sum_eq_single_of_mem (flipBit k x) (mem_univ _)]
    · exact (shifted_nnz ..).trans (ht _)
    intro p _ hp
    simp [nnz,nz,keepRows,shifted,hp.symm]
  simp only [sum_const,card_univ,bits_card,smul_eq_mul,le_refl]

theorem scale_bound (c : K) (L : Matrix (Bits a) J K) (ht : ∀ x, nnz (L x) ≤ t) (p : ZMod 2) :
    entries (scaleRows c L p) ≤ 2^a*t := by
  rw [← bits_card]
  apply entries_degree_bound
  intro x
  refine le_trans ?_ (ht x)
  apply card_le_card
  intro j hj
  exact (mem_nz ..).mpr (right_ne_zero_of_mul ((mem_nz (scaleRows c L p x) j).mp hj))

end FourierEndpoint.WireNetwork.PartialMatch
