import WireNetwork

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} {d : ℕ} [CommRing K] (C : Net K I O V d)

theorem transfer_disjoint_union [DecidableEq V] (A B : Finset V) (disj : Disjoint A B)
    (o : O) (i : I) :
    C.transfer (A ∪ B) o i = (C.direct o i +
      ∑ a ∈ A, C.sink o a * C.forward.signal (A ∪ B) a i) +
      ∑ b ∈ B, C.backward.signal B b o * (C.forward.external b i +
        ∑ a ∈ A, C.forward.edge b a * C.forward.signal (A ∪ B) a i) := by
  let E : Matrix V I K := Matrix.of fun b j => C.forward.external b j +
    ∑ a ∈ A, C.forward.edge b a * C.forward.signal (A ∪ B) a j
  let D : Net K I O V d := { C with forward := { C.forward with external := E } }
  have sig : C.forward.signal (A ∪ B) = D.forward.signal B := by
    apply D.forward.signal_unique
    intro b j
    rw [C.forward.signal_eq, sum_union disj, ← add_assoc]
    rfl
  have eq := D.transfer_eq_backward B o i
  rw [transfer,Matrix.of_apply,← sig] at eq
  rw [transfer,Matrix.of_apply,sum_union disj]
  change C.direct o i + (∑ b ∈ B, C.sink o b * C.forward.signal (A ∪ B) b i) =
    C.direct o i + ∑ b ∈ B, C.backward.signal B b o * (C.forward.external b i +
      ∑ a ∈ A, C.forward.edge b a * C.forward.signal (A ∪ B) a i) at eq
  rw [add_assoc,add_right_inj,add_right_inj]
  exact add_left_cancel eq

end FourierEndpoint.WireNetwork.Net
