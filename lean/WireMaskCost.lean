import WireThreeVolume
import WireOrbitTensor
import WireBinaryPower

open Finset
open scoped Kronecker

namespace FourierEndpoint.WireNetwork.OrbitCover

open Marked Spectral BinaryPhase

variable {X Y H J K : Type} [Field K] [DecidableEq K]
    [Fintype X] [Fintype Y] [Fintype J] [Fintype H] {u t m : ℕ}

theorem entries_rows (B : Matrix Y X K) (Q : Matrix X J K) (h : ∀ x, nnz (Q x) ≤ t) :
    entries (B*Q) ≤ entries B * t := by
  classical
  rw [entries,entries,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have sub : nz ((B*Q) i) ⊆ (nz (B i)).biUnion (fun x => nz (Q x)) := by
    intro j hj
    have ne := (mem_nz _ _).mp hj
    rw [Matrix.mul_apply] at ne
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact mem_biUnion.mpr ⟨x,(mem_nz ..).mpr (left_ne_zero_of_mul hx),
      (mem_nz ..).mpr (right_ne_zero_of_mul hx)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have he := sum_le_sum (s:=nz (B i)) fun x _ => h x
  simpa only [nnz,sum_const,smul_eq_mul] using he

theorem middle_rows (B : Matrix Y Y K) (A : Matrix J Y K) (h : ∀ y, nnz (A.transpose y) ≤ u) :
    entries (A*B*A.transpose) ≤ entries B * u^2 := by
  have hb := entries_rows B.transpose A.transpose h
  rw [← Matrix.transpose_mul,entries_transpose,entries_transpose] at hb
  rw [sq,← mul_assoc]
  exact (entries_rows _ A.transpose h).trans (Nat.mul_le_mul_right u hb)

theorem mask_volume (M : Matrix X Y K) (B : Matrix Y Y K) (W V : Matrix H X K)
    (Q : Matrix X J K) (A : Matrix J Y K) (h : Q*A=M)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    Phi K 3 ((W*M)*B*(V*M).transpose)^3 ≤
      (entries W:ℝ) * entries B * entries V * ((u:ℝ)*t)^2 := by
  have bound := three_volume (W*Q) (A*B*A.transpose) (V*Q).transpose
  rw [entries_transpose] at bound
  have he : (W*Q)*(A*B*A.transpose)*(V*Q).transpose = (W*M)*B*(V*M).transpose := by
    simp only [← h,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he] at bound
  refine bound.trans ?_
  have hw := entries_rows W Q ht
  have hv := entries_rows V Q ht
  have hb := middle_rows B A hu
  calc
    _ ≤ (↑(entries W * t) : ℝ) * ↑(entries B * u^2) * ↑(entries V * t) := by gcongr
    _ = _ := by push_cast; ring

def tupleSplit (X : Type) (m : ℕ) : (Fin (m+1) → X) ≃ X × (Fin m → X) where
  toFun x := (x 0, fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv y := by
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.cons_succ (α:=fun _ => X) y.1 y.2 i

omit [DecidableEq K] in
theorem matrixPower_price {d : ℕ} (hd : 2 ≤ d) (M : Matrix X X K) (m : ℕ) :
    Phi K d (matrixPower m M) = Phi K d M ^ m := by
  induction m with
  | zero =>
    have he : matrixPower 0 M = 1 := by
      classical
      ext i j
      simp [matrixPower,Matrix.one_apply,Subsingleton.elim i j]
    rw [he, Phi_identity d hd]
    simp
  | succ m ih =>
    have h : Phi K d (matrixPower (m+1) M) = Phi K d (M ⊗ₖ matrixPower m M) := by
      have he : matrixPower (m+1) M = (M ⊗ₖ matrixPower m M).submatrix
          (tupleSplit X m) (tupleSplit X m) := by
        ext x y
        rw [matrixPower,Matrix.of_apply,Fin.prod_univ_succ]
        rfl
      rw [he,Phi,price_submatrix]
      rfl
    rw [h,Phi_kronecker hd,ih,pow_succ']

theorem entries_power (B : Matrix X Y K) (m : ℕ) :
    entries (matrixPower m B) = entries B ^ m := sum_power B m

end FourierEndpoint.WireNetwork.OrbitCover
