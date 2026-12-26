import WireExplicit
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-! Bounds for a chosen spectral plane. OpenAI's
`matrix_spectral_plane` provides a jointly convex spectral plane over every field,
and `tangentPlane_fourierPlaneLaws` turns it into one with the Fourier laws. -/
namespace FourierEndpoint.WireNetwork.Spectral

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

noncomputable section

/-- A planar price system with the Fourier laws over the field `F`. -/
def canonicalPlane (F : Type) [Field F] : SpectralPlacementPrices F Plane :=
  tangentPlane (Classical.choose (matrix_spectral_plane F))

theorem canonicalPlane_laws (F : Type) [Field F] : FourierPlaneLaws (canonicalPlane F) :=
  tangentPlane_fourierPlaneLaws _ (Classical.choose_spec (matrix_spectral_plane F))

/-- The spectral price `Φ_d` of the paper, at the rectangle of height one and width `d-1`. -/
def Phi (F : Type) [Field F] (d : ℕ) {O I : Type} [Fintype O] [Fintype I]
    (M : Matrix O I F) : ℝ :=
  price (canonicalPlane F) ((d : ℝ) - 1) M

theorem Phi_fourier {F : Type} [Field F] {G : Type} [AddCommGroup G] [Fintype G]
    (h : Admissible G F) (d : ℕ) (hd : 1 ≤ d) :
    Phi F d (fourierMatrix G F) = (Fintype.card G : ℝ) ^ exponent d :=
  price_fourier _ (canonicalPlane_laws F) h d hd

theorem Phi_walsh {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n d : ℕ) (hd : 1 ≤ d) :
    Phi F d (walshMatrix n F) = ((2 ^ n : ℕ) : ℝ) ^ exponent d :=
  price_walsh _ (canonicalPlane_laws F) h2 n d hd

theorem Phi_identity {F : Type} [Field F] (d : ℕ) (hd : 2 ≤ d) (R : Type) [Fintype R]
    [DecidableEq R] : Phi F d (1 : Matrix R R F) = Fintype.card R := by
  have : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact price_identity _ (canonicalPlane_laws F) this R

end

end FourierEndpoint.WireNetwork.Spectral

namespace FourierEndpoint.WireNetwork.Net

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks Spectral

variable {K : Type} [Field K] [DecidableEq K] {V : Type*} [DecidableEq V] {d : ℕ}

/-- A circuit of depth `d ≥ 2` with `N` outputs
computing `M`, whose wires may skip levels, has at least `d (1-δ) Φ_d(M)` wires whenever
`N (2d)^(d-1) ≤ δ^d Φ_d(M)`. -/
theorem skip_lower {I O : Type} [Fintype I] [Fintype O] (hd : 2 ≤ d) (C : Net K I O V d)
    (U : Finset V) {δ : ℝ} (pos : 0 ≤ δ)
    (large : (Fintype.card O : ℝ) * (2 * (d : ℝ))^(d-1) ≤ δ^d * Phi K d (C.transfer U)) :
    (d : ℝ) * (1-δ) * Phi K d (C.transfer U) ≤ (C.wires U : ℝ) :=
  skip_lower_of_value (canonicalPlane K) (canonicalPlane_laws K) hd C U rfl pos large

/-- A circuit of depth two with `N` outputs, possibly
with wires from inputs to outputs, has at least `2 Φ_2(M) - N` wires. -/
theorem two_lower {I O : Type} [Fintype I] [Fintype O] (C : Net K I O V 2) (U : Finset V) :
    2 * Phi K 2 (C.transfer U) - Fintype.card O ≤ (C.wires U : ℝ) :=
  two_lower_of_value (canonicalPlane K) (canonicalPlane_laws K) C U rfl

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Character tables, with the explicit loss `δ_N`. -/
theorem fourier_skip_lower (h : Admissible G K) (hd : 2 ≤ d)
    (C : Net K G (Character G K) V d) (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    (d : ℝ) * (1 - delta d (Fintype.card G)) * (Fintype.card G : ℝ) ^ exponent d ≤
      (C.wires U : ℝ) :=
  fourier_skip_lower_explicit_of_plane (canonicalPlane K) (canonicalPlane_laws K) h hd C U hM

/-- Character tables in depth two, with direct wires. -/
theorem fourier_two_lower (h : Admissible G K) (C : Net K G (Character G K) V 2)
    (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    2 * (Fintype.card G : ℝ) ^ exponent 2 - Fintype.card G ≤ (C.wires U : ℝ) :=
  fourier_two_lower_of_plane (canonicalPlane K) (canonicalPlane_laws K) h C U hM

/-- The Walsh–Hadamard matrix over a field with `2 ≠ 0`. -/
theorem walsh_skip_lower (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 2 ≤ d)
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    (d : ℝ) * (1 - delta d (2 ^ n)) * ((2 : ℝ) ^ n) ^ exponent d ≤ (C.wires U : ℝ) :=
  walsh_skip_lower_explicit_of_plane (canonicalPlane K) (canonicalPlane_laws K) h2 hd C U hM

theorem walsh_two_lower (h2 : (2 : K) ≠ 0) {n : ℕ}
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 2) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    2 * ((2 : ℝ) ^ n) ^ exponent 2 - 2 ^ n ≤ (C.wires U : ℝ) :=
  walsh_two_lower_of_plane (canonicalPlane K) (canonicalPlane_laws K) h2 C U hM

omit [DecidableEq V] in
/-- The identity matrix of order `N` has `Φ_d = N` and is computed with
`N < d Φ_d` wires. -/
theorem identity_needs_largeness (hd : 2 ≤ d) (R : Type) [Fintype R] [DecidableEq R]
    [Nonempty R] :
    Phi K d (1 : Matrix R R K) = Fintype.card R ∧
      (directNet (K := K) R d (by omega)).transfer ∅ = 1 ∧
      ((directNet (K := K) R d (by omega)).wires ∅ : ℝ) = Fintype.card R ∧
      ((directNet (K := K) R d (by omega)).wires ∅ : ℝ) < d * Phi K d (1 : Matrix R R K) :=
  ⟨Phi_identity d hd R, identity_example (canonicalPlane K) (canonicalPlane_laws K) hd R⟩

end FourierEndpoint.WireNetwork.Net
