import WireMarkedEstimate

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u v w z

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {d : ℕ} {A : Type u} [Fintype A]


variable {I' O' : Type} [Fintype I'] [Fintype O'] {B : Type*} [Fintype B]

def pairTag (w : A → Tag d) (v : B → Tag d) (a : A × B) :=
  w a.1 * v a.2

def pairMatrix (F : A → Matrix O I K) (G : B → Matrix O' I' K) (a : A × B) :=
  Matrix.kronecker (F a.1) (G a.2)

omit [DecidableEq K] [Fintype I] [Fintype I'] [Fintype O] [Fintype O'] in
theorem pair_sum (F : A → Matrix O I K) (G : B → Matrix O' I' K) :
    (∑ a, pairMatrix F G a) = Matrix.kronecker (∑ a, F a) (∑ b, G b) := by
  ext ⟨o,p⟩ ⟨i,j⟩
  rw [Fintype.sum_prod_type,Matrix.sum_apply]
  simp_rw [Matrix.sum_apply]
  change (∑ a, ∑ b, F a o i * G b p j) = (∑ a, F a) o i * (∑ b, G b) p j
  rw [Matrix.sum_apply,Matrix.sum_apply,sum_mul_sum]

theorem entries_pair (X : Matrix O I K) (Y : Matrix O' I' K) :
    entries (Matrix.kronecker X Y) ≤ entries X * entries Y := by
  unfold entries
  rw [Fintype.sum_prod_type,sum_mul_sum]
  exact sum_le_sum fun o _ => sum_le_sum fun p _ => Net.nnz_tensor (X o) (Y p)

theorem mass_pair (w : A → Tag d) (v : B → Tag d)
    (F : A → Matrix O I K) (G : B → Matrix O' I' K) :
    mass (pairTag w v) (pairMatrix F G) ≤ mass w F * mass v G := by
  unfold mass
  rw [Fintype.sum_prod_type,sum_mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [div_mul_div_comm]
  have eq : weight (pairTag w v (a,b)) = weight (w a) * weight (v b) := by
    simp only [pairTag,weight,Pi.mul_apply,Nat.cast_mul,prod_mul_distrib]
  rw [eq]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast entries_pair (F a) (G b)
  unfold weight
  positivity

section Compatibility

variable {A' B' : Type*} [Fintype A'] [Fintype B']

omit [DecidableEq K] [Fintype I] [Fintype O] in
private theorem piece_weight (w : A → Tag d) (F : A → Matrix O I K) (f : Tag d → K)
    (T : Finset (Tag d)) (sub : ∀ a, w a ∈ T) (o : O) (i : I) :
    (∑ a, f (w a) * (F a o i)) = ∑ s ∈ T, f s * piece w F s o i := by
  simp only [piece,Matrix.sum_apply,mul_sum]
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (w a) (sub a)]
  · simp
  intro s _ hs
  simp [Ne.symm hs]

omit [DecidableEq K] [Fintype I] [Fintype O] in
private theorem weight_congr {w : A → Tag d} {w' : A' → Tag d}
    {F : A → Matrix O I K} {F' : A' → Matrix O I K}
    (hs : ∀ s, piece w F s = piece w' F' s) (f : Tag d → K) (o : O) (i : I) :
    (∑ a, f (w a) * F a o i) = ∑ a, f (w' a) * F' a o i := by
  let T := (univ.image w) ∪ (univ.image w')
  rw [piece_weight w F f T (fun a => mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ a)))),
    piece_weight w' F' f T (fun a => mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ a))))]
  simp_rw [hs]

omit [DecidableEq K] [Fintype I] [Fintype O] [Fintype I'] [Fintype O'] in
private theorem piece_pair_expand (w : A → Tag d) (v : B → Tag d)
    (F : A → Matrix O I K) (G : B → Matrix O' I' K) (t : Tag d)
    (o : O) (p : O') (i : I) (j : I') :
    piece (pairTag w v) (pairMatrix F G) t (o,p) (i,j) =
      ∑ a, ∑ b, if w a * v b = t then F a o i * G b p j else 0 := by
  simp only [piece,Fintype.sum_prod_type,pairTag,pairMatrix,Matrix.sum_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases e : w a * v b = t <;> simp only [e,↓reduceIte] <;> rfl

omit [DecidableEq K] [Fintype I] [Fintype O] [Fintype I'] [Fintype O'] in
theorem piece_pair_congr {w : A → Tag d} {v : B → Tag d}
    {w' : A' → Tag d} {v' : B' → Tag d}
    {F : A → Matrix O I K} {G : B → Matrix O' I' K}
    {F' : A' → Matrix O I K} {G' : B' → Matrix O' I' K}
    (hs : ∀ s, piece w F s = piece w' F' s)
    (ht : ∀ s, piece v G s = piece v' G' s) (t : Tag d) :
    piece (pairTag w v) (pairMatrix F G) t = piece (pairTag w' v') (pairMatrix F' G') t := by
  ext ⟨o,p⟩ ⟨i,j⟩
  rw [piece_pair_expand,piece_pair_expand]
  trans ∑ a, ∑ b, if w a * v' b = t then F a o i * G' b p j else 0
  · apply sum_congr rfl
    intro a _
    simpa only [ite_mul,zero_mul] using
      weight_congr ht (fun s => if w a * s = t then F a o i else 0) p j
  rw [sum_comm,sum_comm (s := (univ : Finset A'))]
  apply sum_congr rfl
  intro b _
  simpa only [ite_mul,zero_mul,mul_comm (G' b p j)] using
    weight_congr hs (fun s => if s * v' b = t then G' b p j else 0) o i

end Compatibility

end FourierEndpoint.WireNetwork.Marked
