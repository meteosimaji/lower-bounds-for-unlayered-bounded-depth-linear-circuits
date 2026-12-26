import WireTagField
import WireColumnSpan

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u

variable {K I O : Type} [Field K] {d : ℕ} {A : Type u} [Fintype A]

noncomputable def formalBlock (w : A → Tag d) (F : A → Matrix O I K)
    (h : Fin (d-1)) (j : ℕ) : Matrix O I (TagField K d) :=
  Matrix.of fun o i => ∑ a, if w a h = j then F a o i • tagChar K (w a) else 0

def degrees (w : A → Tag d) (h : Fin (d-1)) := univ.image (fun a => w a h)

noncomputable def formalCost [Fintype I] (w : A → Tag d) (F : A → Matrix O I K)
    (h : Fin (d-1)) : ℕ :=
  ∑ j ∈ degrees w h, (formalBlock w F h j).rank * j

theorem formalBlock_eq {w : A → Tag d} (F : A → Matrix O I K)
    {T : Finset (Tag d)} (hw : ∀ a, w a ∈ T) (h : Fin (d-1)) (j : ℕ) (o : O) (i : I) :
    formalBlock w F h j o i =
      ∑ t ∈ T, if t h = j then piece w F t o i • tagChar K t else 0 := by
  simp only [formalBlock,Matrix.of_apply,piece,Matrix.sum_apply,sum_smul]
  rw [← sum_fiberwise_of_maps_to (g:=w) (t:=T) (fun a _ => hw a)
    (fun a => if w a h = j then F a o i • tagChar K (w a) else 0)]
  apply sum_congr rfl
  intro t _
  rw [sum_filter]
  by_cases e : t h = j
  · rw [ite_eq_left e]
    apply sum_congr rfl
    intro a _
    by_cases he : w a = t <;> simp [he,e]
  rw [ite_eq_right e]
  apply sum_eq_zero
  intro a _
  by_cases he : w a = t <;> simp [he,e]

theorem formalBlock_extract {w : A → Tag d} (F : A → Matrix O I K)
    (pos : ∀ a h, 0 < w a h) (h : Fin (d-1)) {t : Tag d}
    (f : TagField K d →ₗ[K] K)
    (hf : ∀ s : Tag d, (∀ h, 0 < s h) → f (tagChar K s) = if s = t then 1 else 0)
    (o : O) (i : I) :
    f (formalBlock w F h (t h) o i) = piece w F t o i := by
  simp only [formalBlock,Matrix.of_apply,map_sum,piece,Matrix.sum_apply]
  apply sum_congr rfl
  intro a _
  by_cases he : w a = t
  · rw [ite_eq_left (congrFun he h),map_smul,hf _ (pos a),ite_eq_left he,ite_eq_left he,smul_eq_mul,mul_one]
  rw [ite_eq_right he, Matrix.zero_apply]
  split
  · rw [map_smul,hf _ (pos a), ite_eq_right he, smul_zero]
  exact map_zero f

end FourierEndpoint.WireNetwork.Marked
