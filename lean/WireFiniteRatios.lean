import WireAllMain
import WireJointScale

namespace FourierEndpoint.WireNetwork

open Spectral

theorem ratio_at_power_nat {N E a : ℝ} {b k l : ℕ} (hl : l ≠ 0) (ha : 0 ≤ a) (hn : (2:ℝ)^b ≤ N)
    (he : 1 ≤ E) (hex : (k:ℝ) ≤ (b:ℝ)*((E-1)*l)) (ha' : a^l ≤ (2:ℝ)^k) :
    a*N ≤ N^E := by
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hn
  have h : a^l ≤ (N^(E-1))^l := calc
    _ ≤ (2:ℝ)^k := ha'
    _ = (2:ℝ)^(k:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2:ℝ)^((b:ℝ)*((E-1)*l)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hex
    _ = ((2:ℝ)^b)^((E-1)*l) := Real.rpow_natCast_mul (by norm_num) b _
    _ ≤ N^((E-1)*l) := Real.rpow_le_rpow (by positivity) hn (mul_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg _))
    _ = (N^(E-1))^l := Real.rpow_mul_natCast hpos.le _ l
  have h' := (pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hpos.le _) hl).mp h
  apply (mul_le_mul_of_nonneg_right h' hpos.le).trans_eq
  rw [← Real.rpow_add_one hpos.ne',sub_add_cancel]

theorem ratio_at_power {N E a : ℝ} {b k : ℕ} (ha : 0 ≤ a) (hn : (2:ℝ)^b ≤ N)
    (he : 1 ≤ E) (hex : (k:ℝ) ≤ (b:ℝ)*((E-1)*2)) (ha' : a^2 ≤ (2:ℝ)^k) :
    a*N ≤ N^E :=
  ratio_at_power_nat (l:=2) (k:=k) (by decide) ha hn he (by simpa using hex) ha'

private theorem gap_two : (1:ℝ)+13/64 ≤ exponent 2 := by
  have h : (45:ℝ)/32 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [exponent]
  linarith

private theorem gap_three : (1:ℝ)+5/64 ≤ exponent 3 := by
  have h : (143:ℝ)/64 ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [exponent]
  linarith

private theorem gap_four : (1:ℝ)+5/128 ≤ exponent 4 := by
  have h : (101:ℝ)/32 ≤ Real.sqrt 10 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [exponent]
  linarith

theorem certified_two {N S : ℝ} (h : 2*N^exponent 2 - N ≤ S) :
    ((2:ℝ)^16 ≤ N → (2-1/8)*N^exponent 2 ≤ S) ∧
    ((2:ℝ)^64 ≤ N → (2-1/8192)*N^exponent 2 ≤ S) ∧
    ((2:ℝ)^128 ≤ N → (2-1/67108864)*N^exponent 2 ≤ S) := by
  have g := gap_two
  have e : 1 ≤ exponent 2 := by linarith
  refine ⟨fun hN => ?_,fun hN => ?_,fun hN => ?_⟩
  · have l := ratio_at_power (k:=6) (a:=8) (by norm_num) hN e (by norm_num; linarith) (by norm_num)
    linarith
  · have l := ratio_at_power (k:=26) (a:=8192) (by norm_num) hN e (by norm_num; linarith) (by norm_num)
    linarith
  · have l := ratio_at_power (k:=52) (a:=67108864) (by norm_num) hN e (by norm_num; linarith) (by norm_num)
    linarith

theorem certified_three {N S : ℝ} (h : 3*N^exponent 3 - 2*N ≤ S) :
    ((2:ℝ)^16 ≤ N → 2*N^exponent 3 ≤ S) ∧
    ((2:ℝ)^64 ≤ N → (3-1/16)*N^exponent 3 ≤ S) ∧
    ((2:ℝ)^128 ≤ N → (3-1/512)*N^exponent 3 ≤ S) := by
  have g := gap_three
  have e : 1 ≤ exponent 3 := by linarith
  refine ⟨fun hN => ?_,fun hN => ?_,fun hN => ?_⟩
  · have l := ratio_at_power (k:=2) (a:=2) (by norm_num) hN e (by norm_num; linarith) (by norm_num)
    linarith
  · have l := ratio_at_power (k:=10) (a:=32) (by norm_num) hN e (by norm_num; linarith) (by norm_num)
    linarith
  · have l := ratio_at_power (k:=20) (a:=1024) (by norm_num) hN e (by norm_num; linarith) (by norm_num)
    linarith

theorem certified_four_small {N S : ℝ} (h : 4*N^exponent 4 ≤ 16/7*S + (4-16/7)*N)
    (hN : (2:ℝ)^16 ≤ N) : 5/4*N^exponent 4 ≤ S := by
  have g := gap_four
  have hP := ratio_at_power_nat (l:=8) (k:=5) (a:=3/2) (E:=exponent 4)
    (by decide) (by norm_num) hN (by linarith) (by norm_num; linarith) (by norm_num)
  linarith only [hP,h]

def FourGuarantees (N S : ℝ) : Prop :=
    ((2:ℝ)^64 ≤ N → 13/5*N^exponent 4 ≤ S) ∧
    ((2:ℝ)^128 ≤ N → 13/4*N^exponent 4 ≤ S)

theorem certified_four {N S : ℝ}
    (h : ∀ z : ℝ, 0 ≤ z → z < 1 → (8*z+4)*N^exponent 4 - (6+4*(z^4/(1-z^2)^2))*N ≤ 3*S) :
    FourGuarantees N S := by
  have g := gap_four
  have e : 1 ≤ exponent 4 := by linarith
  constructor
  · intro hN
    have l := ratio_at_power (k:=5) (a:=28/5) (by norm_num) hN e (by norm_num; linarith)
      (by norm_num)
    have h' := h (2/3) (by norm_num) (by norm_num)
    norm_num at h'
    linarith
  · intro hN
    have l := ratio_at_power (k:=10) (a:=32) (by norm_num) hN e (by norm_num; linarith) (by norm_num)
    have h' := h (4/5) (by norm_num) (by norm_num)
    norm_num at h'
    linarith

namespace Net

open OAI.LinearAlgebra.FiniteFourier

variable {K : Type} [Field K] [DecidableEq K] {V : Type*} [DecidableEq V]
  {G : Type} [AddCommGroup G] [Fintype G]

theorem fourier_four_small (h : Admissible G K)
    (C : Net K G (Character G K) V 4) (U : Finset V) (hM : C.transfer U = fourierMatrix G K)
    (hN : (2:ℝ)^16 ≤ Fintype.card G) :
    5/4*(Fintype.card G:ℝ)^exponent 4 ≤ (C.wires U:ℝ) := by
  have bound := C.all_sizes_lower (c:=16/7) (by decide) U (by norm_num) (by norm_num) (by norm_num)
  rw [hM,Phi_fourier h 4 (by decide),card_character G K h,min_self] at bound
  exact certified_four_small (by simpa using bound) hN

theorem walsh_four_small (h2 : (2 : K) ≠ 0) {n : ℕ}
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 4) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) (hn : 16 ≤ n) :
    5/4*((2:ℝ)^n)^exponent 4 ≤ (C.wires U:ℝ) := by
  have bound := C.all_sizes_lower (c:=16/7) (by decide) U (by norm_num) (by norm_num) (by norm_num)
  rw [hM,Phi_walsh h2 n 4 (by decide),min_self] at bound
  exact certified_four_small (by simpa [ZMod.card] using bound)
    (pow_le_pow_right₀ (by norm_num) hn)

theorem fourier_four_guarantees (h : Admissible G K)
    (C : Net K G (Character G K) V 4) (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    FourGuarantees (Fintype.card G) (C.wires U) :=
  certified_four (fun _ hz hl => C.fourier_four_blend h U hM hz hl)

theorem walsh_four_guarantees (h2 : (2 : K) ≠ 0) {n : ℕ}
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 4) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    FourGuarantees ((2:ℝ)^n) (C.wires U) :=
  certified_four (fun _ hz hl => C.walsh_four_blend h2 U hM hz hl)

end Net
end FourierEndpoint.WireNetwork
