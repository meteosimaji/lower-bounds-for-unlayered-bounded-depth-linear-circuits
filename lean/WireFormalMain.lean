import WireFormalNet
import WireSharpMain

open Finset

namespace FourierEndpoint.WireNetwork

open Marked

namespace Net

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] (C : Net K I O V d)

open OAI.LinearAlgebra.FiniteFourier Spectral

theorem formal_volume (hd : 2 ≤ d) (U : Finset V) :
    Phi K d (C.transfer U)^d ≤ C.effectiveMass U * ∏ h, (C.effectiveRank U h : ℝ) :=
  C.price_effective hd _ (canonical_cap K hd) U

theorem formal_lower (hd : 2 ≤ d) (U : Finset V) :
    (d:ℝ) * Phi K d (C.transfer U) ≤
      C.effectiveMass U + ∑ h, (C.effectiveRank U h : ℝ) :=
  C.effective_sum hd _ (canonical_cap K hd) U

theorem formal_deficit [DecidableEq V] (hd : 2 ≤ d) (U : Finset V) :
    (d:ℝ) * Phi K d (C.transfer U) + (C.sourceWires U - C.effectiveMass U) +
      (∑ h, ((C.outWires U h : ℝ) + C.skipCost U h - C.effectiveRank U h)) ≤
      (C.wires U : ℝ) + ∑ h, (C.skipCost U h : ℝ) := by
  have bound := C.formal_lower hd U
  have total : (C.sourceWires U : ℝ) + ∑ h, (C.outWires U h : ℝ) = C.wires U := by
    exact_mod_cast C.wire_budget U
  rw [sum_sub_distrib,sum_add_distrib]
  linarith

theorem fourier_formal {G : Type} [AddCommGroup G] [Fintype G]
    (h : Admissible G K) (hd : 2 ≤ d)
    (D : Net K G (Character G K) V d) (U : Finset V)
    (hM : D.transfer U = fourierMatrix G K) :
    ((Fintype.card G:ℝ)^exponent d)^d ≤
      D.effectiveMass U * ∏ j, (D.effectiveRank U j : ℝ) := by
  have hh := D.formal_volume hd U
  rwa [hM,Phi_fourier h d (by omega)] at hh

end Net

end FourierEndpoint.WireNetwork
