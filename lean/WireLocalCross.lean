import WireLocalDegree
import WireLocalMean

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open Spectral PartialMatch Marked BinaryPhase

variable {K L I J O G X : Type} [Field K] [DecidableEq K]
    [Fintype J] [Fintype I] [Fintype O] {a : ℕ}

theorem cross_gram [DecidableEq I] (Q R : Matrix O J K) (A B : Matrix J I K) (z : I → K) :
    Phi K 3 ((Q*A)*Matrix.diagonal z*(R*B).transpose)^3 ≤
      (∑ j, (nnz (A.transpose j) : ℝ) * nnz (B.transpose j)) *
        (((entries Q : ℝ)+entries R)/2)^2 := by
  let C := Dense.completeNet (d:=1) (by decide) Q
  let D := Dense.completeNet (d:=1) (by decide) R
  have h := C.sandwich_volume D.reversed (A * Matrix.diagonal z * B.transpose)
  have hw (U : Matrix O J K) :
      (Dense.completeNet (d:=1) (by decide) U).wires univ = entries U := by
    simp [Dense.completeNet, Net.wires, Net.inside, Net.bypass, entries]
  unfold C D at h
  rw [Net.reversed_transfer, Net.reversed_wires, hw, hw,
    Dense.complete_transfer, Dense.complete_transfer] at h
  norm_num only [Nat.reduceAdd,Nat.reduceSub,zero_mul,add_zero,Nat.cast_ofNat,Nat.cast_add] at h
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have he := entries_weighted_pair A B z
  rw [Matrix.mul_assoc] at he
  exact_mod_cast he

theorem entries_map [Field L] [DecidableEq L] (f : K →+* L) (Q : Matrix O J K) :
    entries (Q.map f) = entries Q :=
  sum_congr rfl (fun o _ => nnz_mapField f (Q o))

theorem cross_disjointness (Q R : Matrix (Bits a) J K) (A B : Matrix J (Bits a) K)
    (hq : Q*A = disjointnessMatrix a K) (hr : R*B = disjointnessMatrix a K) :
    (((2:ℝ)^a)^exponent 3)^3 ≤
      (∑ j, (nnz (A.transpose j) : ℝ) * nnz (B.transpose j)) *
        (((entries Q : ℝ)+entries R)/2)^2 := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨z,hz⟩ := gram_price_extension K (d:=3) (by decide) (Or.inr hq)
  have h := cross_gram (Q.map f) (R.map f) (A.map f) (B.map f) z
  have hn (M : Matrix J (Bits a) K) (j) :
      nnz ((M.map f).transpose j) = nnz (M.transpose j) :=
    nnz_mapField f (M.transpose j)
  rw [← Matrix.map_mul, ← Matrix.map_mul, hr, ← hq, hz, entries_map, entries_map] at h
  simpa only [hn] using h

variable [Fintype X] [Group G] [Fintype G]

noncomputable def mean (Q : Matrix X J K) : ℝ := (entries Q : ℝ) / Fintype.card X

theorem mean_nonneg (Q : Matrix X J K) : 0 ≤ mean Q := by unfold mean; positivity

theorem Orbit.sum_row (A : Orbit G X) (Q : Matrix X J K) (x : X) :
    (∑ g, (nnz (Q (A.perm g x)) : ℝ)) = Fintype.card G * mean Q := by
  have hx : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have h := A.sum (fun y => (nnz (Q y) : ℝ)) x
  rw [mean,entries,Nat.cast_sum,← mul_div_assoc,eq_div_iff hx,mul_comm]
  exact h

theorem Orbit.sum_entries (A : Orbit G X) (Q : Matrix X J K) (f : Bits a → X) :
    (∑ g, (entries (Q.submatrix (A.perm g ∘ f) id) : ℝ)) =
      Fintype.card G * ((2:ℝ)^a * mean Q) := by
  change (∑ g, (↑(∑ x, nnz (Q (A.perm g (f x)))) : ℝ)) = _
  simp_rw [Nat.cast_sum]
  rw [sum_comm]
  simp only [A.sum_row, sum_const, card_univ, nsmul_eq_mul, Bits, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  ring

end FourierEndpoint.WireNetwork.LocalBlock
