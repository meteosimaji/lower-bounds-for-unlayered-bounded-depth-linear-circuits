import WireWalshGate

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

variable {K : Type} [Field K]

def partner (x : Cube 2) : Cube 2 :=
  Fin.cases (x 1 + 1) (fun _ => x 0 + 1)

theorem partner_involutive : Function.Involutive partner := by
  intro x
  funext i
  have h (z : ZMod 2) : z + 1 + 1 = z := by revert z; decide
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h _
  · have hj : j = 0 := Subsingleton.elim _ _
    rw [hj]
    exact h _

private theorem four_int (x y : Cube 2) :
    signs 2 x y - bent 1 x * bent 1 y =
      if y = partner x then 2 * signs 2 x y else 0 := by
  revert x y
  decide

theorem four_corrections (x y : Cube 2) :
    (bentGate 1 K).direct x y =
      if y = partner x then 2 * had 2 K x y else 0 := by
  change had 2 K x y - phase 1 K x * phase 1 K y = _
  simp only [phase,had,Matrix.map_apply,Int.coe_castRingHom]
  rw [← Int.cast_mul, ← Int.cast_sub, four_int]
  split <;> simp

variable [DecidableEq K]

theorem four_rank_one (h2 : (2:K) ≠ 0) :
    (bentGate 1 K).inside univ = 8 ∧ (bentGate 1 K).bypass = 4 ∧
      (bentGate 1 K).wires univ = 12 := by
  rw [bentGate_inside,bentGate_bypass h2,bentGate_wires h2]
  decide

end FourierEndpoint.WireNetwork.RankOne
