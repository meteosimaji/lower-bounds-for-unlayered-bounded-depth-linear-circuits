import WireMarkedRank

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u v w z

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {d : ℕ} {A : Type u} [Fintype A]


theorem entries_zero : entries (0 : Matrix O I K) = 0 := by
  simp [entries,nnz,nz]

theorem entries_add (M N : Matrix O I K) :
    entries (M + N) ≤ entries M + entries N := by
  classical
  rw [entries,entries,entries,← sum_add_distrib]
  apply sum_le_sum
  intro o _
  refine le_trans (card_le_card ?_) (card_union_le (nz (M o)) (nz (N o)))
  intro i hi
  rw [mem_union,mem_nz,mem_nz]
  rw [mem_nz,Matrix.add_apply] at hi
  by_contra! h
  exact hi (by rw [h.1,h.2,zero_add])

omit [Fintype A] in
theorem entries_sum (B : Finset A) (F : A → Matrix O I K) :
    entries (∑ a ∈ B, F a) ≤ ∑ a ∈ B, entries (F a) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [entries_zero]
  | @insert b S hb ih =>
    rw [sum_insert hb,sum_insert hb]
    exact (entries_add _ _).trans (Nat.add_le_add_left ih _)

noncomputable def weight (t : Tag d) : ℝ := ∏ h, (t h : ℝ)

noncomputable def mass (w : A → Tag d) (F : A → Matrix O I K) : ℝ :=
  ∑ a, (entries (F a) : ℝ) / weight (w a)

theorem mass_nonneg (w : A → Tag d) (F : A → Matrix O I K) :
    0 ≤ mass w F := sum_nonneg fun _ _ => by unfold weight; positivity

theorem entries_type {w : A → Tag d} {F : A → Matrix O I K}
    {b : ℝ} (pos : ∀ a h, 0 < w a h) (hm : mass w F ≤ b) (t : Tag d) :
    (entries (piece w F t) : ℝ) ≤ b * weight t := by
  have ht : 0 ≤ weight t := by unfold weight; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm ht)
  unfold piece mass
  rw [sum_mul]
  refine (Nat.cast_le.mpr (entries_sum _ _)).trans ?_
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro a _
  by_cases he : w a = t
  · rw [ite_eq_left he,← he,div_mul_cancel₀]
    exact (Finset.prod_pos fun h _ => Nat.cast_pos.mpr (pos a h) : 0 < weight (w a)).ne'
  rw [ite_eq_right he,entries_zero,Nat.cast_zero]
  unfold weight
  positivity

variable {w : A → Tag d} {F : A → Matrix O I K}

theorem price_type (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p) (t : Tag d)
    {T : Finset (Tag d)} {b : ℝ} {c : Fin (d-1) → ℕ} (pos : ∀ a h, 0 < w a h)
    (hm : mass w F ≤ b) (hc : ∀ h t, (piece w F t).rank * t h ≤ T.card * c h) :
    p.value (piece w F t) ^ d ≤
      (T.card : ℝ)^(d-1) * (b * ∏ h, (c h : ℝ)) := by
  let X := piece w F t
  refine (cap X).trans ((mul_le_mul_of_nonneg_right
    (entries_type pos hm t) (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_)
  have he : (∏ h, (X.rank : ℝ) * t h) ≤ ∏ h, (T.card : ℝ) * c h := by
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro h _
    exact_mod_cast hc h t
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at he
  unfold weight
  change b * (∏ h, (t h : ℝ)) * (X.rank : ℝ) ^ (d - 1) ≤ _
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left he
    ((mass_nonneg w F).trans hm)).trans_eq (by ring))

theorem price_sum {β : Type*} (p : TensorPrice.{0,0} K ℝ d)
    (T : Finset β) (G : β → Matrix O I K) :
    p.value (∑ t ∈ T, G t) ≤ ∑ t ∈ T, p.value (G t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [p.unit.zero]
  | @insert t S ht ih =>
    rw [sum_insert ht,sum_insert ht]
    exact (p.unit.add _ _).trans (add_le_add (le_refl _) ih)

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem sum_piece (T : Finset (Tag d)) (hw : ∀ a, w a ∈ T) :
    (∑ t ∈ T, piece w F t) = ∑ a, F a := by
  unfold piece
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [sum_ite_eq,ite_eq_left (hw a)]

theorem price_coarse (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    {T : Finset (Tag d)} {b : ℝ} {c : Fin (d-1) → ℕ}
    (ne : T.Nonempty) (hw : ∀ a, w a ∈ T) (pos : ∀ a h, 0 < w a h)
    (hm : mass w F ≤ b) (hc : ∀ h t, (piece w F t).rank * t h ≤ T.card * c h) :
    p.value (∑ a, F a) ^ d ≤
      (T.card : ℝ)^(d+(d-1)) * (b * ∏ h, (c h : ℝ)) := by
  obtain ⟨t,_,high⟩ := exists_max_image T (fun s => p.value (piece w F s)) ne
  have h : p.value (∑ a, F a) ≤ (T.card:ℝ)*p.value (piece w F t) := by
    rw [← sum_piece T hw]
    refine (price_sum p T (piece w F)).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum high)
  refine (pow_le_pow_left₀ (p.unit.pos _) h d).trans ?_
  rw [mul_pow,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (price_type p cap t pos hm hc) (by positivity)

end FourierEndpoint.WireNetwork.Marked
