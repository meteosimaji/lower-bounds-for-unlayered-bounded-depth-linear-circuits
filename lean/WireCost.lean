import WireSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local support bound with the exact arithmetic-geometric mean factor.
All powers and budgets in the final inequalities are natural numbers. -/
namespace FourierEndpoint.WireNetwork

theorem power_tangent {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n : R)+1)*y*x^n ≤ y^(n+1) + n*x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_right ih hy
    have sq : 0 ≤ ((n : R)+1) * x^n * (x-y)^2 := by positivity
    rw [Nat.cast_succ]
    simp only [pow_succ] at step ⊢
    linear_combination step + sq

/-- The arithmetic-geometric mean inequality on d-1 copies of the
larger degree and one copy of the smaller degree, after rescaling. -/
theorem scaled_area (a b d : ℕ) (hd : 2 ≤ d) :
    d^d * (a^(d-1)*b) ≤ (d-1)^(d-1) * (a+b)^d := by
  cases d with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel]
    have t : (k+1) * (k*(a+b)) * ((k+1)*a)^k ≤
        (k*(a+b))^(k+1) + k * ((k+1)*a)^(k+1) := by
      exact_mod_cast power_tangent (R := ℤ) k (↑(k+1 : ℕ) * a) (k * (↑a + (b : ℤ)))
        (by positivity) (by positivity)
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
    apply Nat.le_of_add_le_add_right (b := k * ((k+1)*a)^(k+1))
    calc
      _ = (k+1) * (k*(a+b)) * ((k+1)*a)^k := by rw [pow_succ,pow_succ,mul_pow]; ring
      _ ≤ _ := t
      _ = _ := by rw [mul_pow k,pow_succ k k]; ring

variable {K I O V : Type*} {d : ℕ}

/-- One outer product, with the two degrees at the instant of deletion.
The smaller degree also pays for one unit of rank when the term is nonzero. -/
structure Piece (K I O : Type*) [Zero K] [DecidableEq K] [Fintype I] [Fintype O] (d : ℕ) where
  col : O → K
  row : I → K
  major : ℕ
  minor : ℕ
  ordered : minor ≤ major
  area : nnz col * nnz row ≤ major^(d-1) * minor

variable [CommRing K] [DecidableEq K] [Fintype I] [Fintype O]

namespace Piece

variable (p : Piece K I O d)

def matrix : Matrix O I K := Matrix.vecMulVec p.col p.row

def cost : ℕ := p.major + p.minor

theorem area_major (hd : 0 < d) : nnz p.col * nnz p.row ≤ p.major^d := by
  apply p.area.trans
  apply (Nat.mul_le_mul_left (p.major^(d-1)) p.ordered).trans
  rw [← pow_succ, Nat.sub_add_cancel hd]

theorem area_scaled (hd : 2 ≤ d) :
    d^d * (nnz p.col * nnz p.row) ≤ (d-1)^(d-1) * p.cost^d :=
  (Nat.mul_le_mul_left _ p.area).trans (scaled_area _ _ _ hd)

theorem matrix_zero (h : p.minor = 0) : p.matrix = 0 := by
  ext i j
  rw [matrix,Matrix.vecMulVec_apply,Matrix.zero_apply]
  by_contra ne
  obtain ⟨a,b⟩ := ne_zero_and_ne_zero_of_mul ne
  have pos := Nat.mul_pos (Finset.card_pos.mpr ⟨i,(mem_nz ..).mpr a⟩)
    (Finset.card_pos.mpr ⟨j,(mem_nz ..).mpr b⟩)
  have bad := lt_of_lt_of_le pos p.area
  simp [h] at bad

end Piece

namespace Net

open Finset

variable [DecidableEq V] (G : Net K I O V d)

/-- Delete a vertex of maximum current in- or out-degree. Every internal
wire disappears exactly once, including wires that skip levels. -/
theorem decompose (U : Finset V) :
    ∃ L : List (Piece K I O d), L.length = U.card ∧
      (L.map Piece.cost).sum = G.inside U ∧
      (L.map Piece.matrix).sum + G.direct = G.transfer U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨p,hp,high⟩ := exists_max_image U (G.peak U) h
      let head : Piece K I O d :=
        ⟨G.backward.signal U p, G.forward.signal (U.erase p) p,
          G.peak U p, G.other U p, (min_le_left _ _).trans (le_max_left _ _),
          G.area_le hp high⟩
      obtain ⟨L,len,cost,mat⟩ := ih _ (erase_ssubset hp)
      refine ⟨head :: L, ?_, ?_, ?_⟩
      · rw [List.length_cons,len,card_erase_add_one hp]
      · rw [List.map_cons,List.sum_cons,cost,G.inside_erase hp]
        rfl
      · rw [List.map_cons,List.sum_cons,add_assoc,mat,G.transfer_erase hp]
        rfl
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨[],by simp [inside,G.transfer_empty]⟩

end Net

end FourierEndpoint.WireNetwork
