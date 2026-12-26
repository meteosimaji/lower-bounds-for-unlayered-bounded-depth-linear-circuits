import WireDense
import WirePaths
import Mathlib.Data.Fintype.Option

open Finset

namespace FourierEndpoint.WireNetwork.Dense

open scoped Classical

variable {K I O : Type} {r d : ℕ} [Field K]

def spike (z : K) (u v : Option (Fin r)) : K :=
  if ∃ j : Fin r, some j = u ∧ some j = v then z else 0

def core (z : K) (r : ℕ) : Matrix (Option (Fin r)) (Option (Fin r)) K :=
  Matrix.of fun u v => spike z u v + 1

theorem core_rank (z : K) (hz : z ≠ 0) (r : ℕ) :
    (core z r).rank = r+1 := by
  have inj : Function.Injective (core z r).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have e (i) : ∑ j, (spike z i j + 1) * x j = 0 := congrFun hx i
    have sum : ∑ j, x j = 0 := by simpa [spike] using e none
    have pos (i : Fin r) : x (some i) = 0 := by
      have h := e (some i)
      simp only [add_mul,one_mul,sum_add_distrib,sum,add_zero] at h
      rw [Fintype.sum_option] at h
      have : z * x (some i) = 0 := by simpa [spike,ite_mul] using h
      exact (mul_eq_zero.mp this).resolve_left hz
    rw [Fintype.sum_option] at sum
    ext i
    rcases i with _|i
    · simpa [pos] using sum
    · exact pos i
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_fintype_fun_eq_card,
    Fintype.card_option,Fintype.card_fin]

noncomputable def label (a : Option (Fin r) ↪ O) (o : O) : Option (Fin r) :=
  if h : ∃ j, a (some j) = o then some h.choose else none

theorem label_some (a : Option (Fin r) ↪ O) (o : O) (i : Fin r) :
    some i = label a o ↔ a (some i) = o := by
  unfold label
  split
  · rename_i h
    exact ⟨fun he => (congrArg a he).trans h.choose_spec,
      fun he => a.injective (he.trans h.choose_spec.symm)⟩
  · rename_i h
    exact iff_of_false (by simp) fun he => h ⟨i,he⟩

theorem label_apply (a : Option (Fin r) ↪ O) (i : Option (Fin r)) : label a (a i) = i := by
  cases i with
  | none => simp [label,a.injective.eq_iff]
  | some j => exact ((label_some a _ _).mpr rfl).symm

variable (z : K) (a : Option (Fin r) ↪ O) (b : Option (Fin r) ↪ I)

noncomputable def model : Matrix O I K := (core z r).submatrix (label a) (label b)

theorem model_rank [Fintype I] (hz : z ≠ 0) :
    (model z a b).rank = r+1 := by
  have he : (model z a b).submatrix a b = core z r := by
    ext
    simp [model,label_apply]
  rw [← core_rank z hz r]
  refine ((core z r).rank_submatrix_le _ _).antisymm ?_
  exact (congrArg Matrix.rank he).ge.trans ((model z a b).rank_submatrix_le a b)

theorem model_dense (hp : z + 1 ≠ 0) (o : O) (i : I) :
    model z a b o i ≠ 0 := by
  simp only [model,Matrix.submatrix_apply,core,Matrix.of_apply,spike]
  split <;> simp [hp]

end FourierEndpoint.WireNetwork.Dense
