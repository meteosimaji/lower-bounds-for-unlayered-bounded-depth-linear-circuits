import WireBinaryPlane
import WireMain

namespace FourierEndpoint.WireNetwork.BinaryPhase

open OAI.LinearAlgebra.FiniteFourier FourierEndpoint.WireNetwork.Spectral
open scoped Kronecker

variable {K : Type} [Field K] {a : K} {d : ℕ}

def bits (n : ℕ) : (Fin (n+1) → ZMod 2) ≃ Fin 2 × (Fin n → ZMod 2) where
  toFun x := (x 0, fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv y := by
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.cons_succ (α := fun _ => ZMod 2) (y.1 : ZMod 2) y.2 i

def power (a : K) (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K :=
  Matrix.of fun x y => ∏ i, seed a (x i) (y i)

theorem power_succ (a : K) (n : ℕ) :
    power a (n+1) = (seed a ⊗ₖ power a n).submatrix (bits n) (bits n) := by
  ext x y
  rw [power, Matrix.of_apply, Fin.prod_univ_succ]
  rfl

theorem power_zero (a : K) : power a 0 = 1 := by
  ext x y
  rw [power, Matrix.of_apply, Matrix.one_apply]
  simp [Subsingleton.elim x y]

theorem Phi_kronecker {I O X Y : Type} [Fintype I] [Fintype O] [Fintype X] [Fintype Y]
    (hd : 2 ≤ d) (M : Matrix O I K) (B : Matrix X Y K) :
    Phi K d (M ⊗ₖ B) = Phi K d M * Phi K d B := by
  have hpos : (0 : ℝ) < (d:ℝ) - 1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨χ, hχ⟩ := exists_point _ (canonicalPlane_laws K) hpos
  unfold Phi
  rw [← hχ, ← hχ, ← hχ]
  exact phasePointValue_kronecker χ M B

variable [Infinite K]

theorem Phi_seed (ha : a ≠ 0) (ha' : a ≠ 1) (hd : 1 ≤ d) :
    Phi K d (seed a) = (2:ℝ)^exponent d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hlog := price_log (canonicalPlane K) ((d : ℝ) - 1) (by linarith) (seed_ne a)
  rw [rectangle_seed _ (canonicalPlane_laws K) ha ha' zero_le_one, one_pow,
    show 1 + ((d : ℝ) - 1) = d by ring] at hlog
  have hpos := price_pos (canonicalPlane K) ((d : ℝ)-1) (seed_ne a)
  unfold Phi
  rw [← Real.rpow_logb (b:=2) (by norm_num) (by norm_num) hpos]
  congr 1
  rw [exponent, eq_div_iff (by linarith : (d:ℝ) ≠ 0), mul_comm]
  exact hlog

theorem Phi_power (ha : a ≠ 0) (ha' : a ≠ 1) (n : ℕ) (hd : 2 ≤ d) :
    Phi K d (power a n) = ((2:ℝ)^n)^exponent d := by
  induction n with
  | zero =>
    rw [power_zero, Phi_identity d hd]
    simp
  | succ n ih =>
    have reindex : Phi K d (power a (n+1)) = Phi K d (seed a ⊗ₖ power a n) := by
      rw [power_succ, Phi, price_submatrix]
      rfl
    rw [reindex,Phi_kronecker hd,Phi_seed ha ha' (by omega),ih,pow_succ',Real.mul_rpow
      (by positivity) (by positivity)]

end FourierEndpoint.WireNetwork.BinaryPhase
