import WireSharp
import WireMain

open Finset

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier Spectral

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] [DecidableEq V]

theorem Spectral.canonical_cap (K : Type) [Field K] [DecidableEq K]
    (hd : 2 ≤ d) :
    Marked.Cap (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd) := by
  intro X Y instX instY M
  have eq : supp M = Marked.entries M := by
    apply sum_congr rfl
    intro o _
    unfold nnz nz
    congr 1
    ext i
    simp
  have h := price_supp_rank (canonicalPlane K) (canonicalPlane_laws K) (d-1) M
  rw [eq,Nat.sub_add_cancel (by omega : 1 ≤ d),
    Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h
  exact h

namespace Net

theorem sharp_volume (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V) :
    Phi K d (C.transfer U)^d ≤ (C.sourceWires U : ℝ) *
      ∏ h, ((C.outWires U h : ℝ) + C.skipCost U h) := by
  have h := C.price_adjusted_volume hd _ (canonical_cap K hd) U
  rw [← Nat.cast_prod, C.adjusted_prod,Nat.cast_mul,Nat.cast_prod] at h
  simp only [Nat.cast_add] at h
  exact h

theorem rank_error_lower (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V) :
    (d:ℝ) * Phi K d (C.transfer U) ≤ (C.wires U : ℝ) + ∑ h, (C.skipCost U h : ℝ) :=
  C.price_rank_error hd _ (canonical_cap K hd) U

theorem endpoint_lower (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V) :
    (d:ℝ) * Phi K d (C.transfer U) ≤ (C.wires U : ℝ) +
      ((d:ℝ)-1) * ↑(min (Fintype.card I) (Fintype.card O)) :=
  C.price_endpoint hd _ (canonical_cap K hd) U

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem fourier_endpoint (h : Admissible G K) (hd : 2 ≤ d)
    (C : Net K G (Character G K) V d) (U : Finset V)
    (hM : C.transfer U = fourierMatrix G K) :
    (d:ℝ)*(Fintype.card G:ℝ)^exponent d - ((d:ℝ)-1)*(Fintype.card G:ℝ)
      ≤ (C.wires U:ℝ) := by
  have hh := C.endpoint_lower hd U
  rw [hM,Phi_fourier h d (by omega),card_character G K h,min_self] at hh
  exact sub_le_iff_le_add.mpr hh

theorem walsh_endpoint (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 2 ≤ d)
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    (d:ℝ)*((2:ℝ)^n)^exponent d - ((d:ℝ)-1)*(2:ℝ)^n ≤ (C.wires U:ℝ) := by
  have hh := C.endpoint_lower hd U
  rw [hM,Phi_walsh h2 n d (by omega),min_self] at hh
  apply sub_le_iff_le_add.mpr
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] using hh

end Net

namespace Unleveled

variable [Fintype V]

theorem endpoint_lower (G : Unleveled K I O V) (hd : 2 ≤ d)
    (h : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M) :
    (d:ℝ) * Phi K d M ≤ (G.wires : ℝ) +
      ((d:ℝ)-1) * ↑(min (Fintype.card I) (Fintype.card O)) :=
  G.price_endpoint hd _ (canonical_cap K hd) h hm

theorem fourier_endpoint {G : Type} [AddCommGroup G] [Fintype G]
    (h : Admissible G K) (hd : 2 ≤ d) (C : Unleveled K G (Character G K) V)
    (hc : C.DepthAtMost d) (hm : C.Computes (fourierMatrix G K)) :
    (d:ℝ)*(Fintype.card G:ℝ)^exponent d - ((d:ℝ)-1)*(Fintype.card G:ℝ)
      ≤ (C.wires:ℝ) :=
  ((C.normalize hc).fourier_endpoint h hd univ (C.normalize_transfer hc hm)).trans
    (Nat.cast_le.mpr (C.normalize_wires hc))

theorem walsh_endpoint (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 2 ≤ d)
    (C : Unleveled K (Fin n → ZMod 2) (Fin n → ZMod 2) V)
    (hc : C.DepthAtMost d) (hm : C.Computes (walshMatrix n K)) :
    (d:ℝ)*((2:ℝ)^n)^exponent d - ((d:ℝ)-1)*(2:ℝ)^n ≤ (C.wires:ℝ) :=
  ((C.normalize hc).walsh_endpoint h2 hd univ (C.normalize_transfer hc hm)).trans
    (Nat.cast_le.mpr (C.normalize_wires hc))

end Unleveled

end FourierEndpoint.WireNetwork
