import WireFormalBlock

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u

variable {K I O : Type} [Field K] {d : ℕ} {A : Type u} [Fintype A] [Fintype I]

theorem formal_piece_rank {w : A → Tag d} (F : A → Matrix O I K)
    {T : Finset (Tag d)} (hw : ∀ a, w a ∈ T) (pos : ∀ a h, 0 < w a h)
    (h : Fin (d-1)) {t : Tag d} (ht : ∀ k, 0 < t k) :
    (piece w F t).rank ≤ T.card * (formalBlock w F h (t h)).rank := by
  classical
  obtain ⟨f,hf⟩ := extract_tag K t ht
  obtain ⟨J,_,a,V,hj,he⟩ := column_span (formalBlock w F h (t h))
  let X : Matrix O (↥T × J) K :=
    Matrix.of fun o p => if p.1.val h = t h then piece w F p.1.val o (a p.2) else 0
  let Y : Matrix (↥T × J) I K :=
    Matrix.of fun p i => f (tagChar K p.1.val * V p.2 i)
  have eq : X * Y = piece w F t := by
    ext o i
    rw [← formalBlock_extract F pos h f hf,← he,Matrix.mul_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,sum_comm,map_sum]
    apply sum_congr rfl
    intro j _
    rw [Matrix.submatrix_apply,id_eq,formalBlock_eq F hw,sum_mul,map_sum,
      ← sum_attach T]
    rw [show T.attach = (univ : Finset ↥T) from eq_univ_of_forall (fun _ => mem_attach _ _)]
    apply sum_congr rfl
    intro s _
    simp only [X,Y,Matrix.of_apply]
    split
    · rw [smul_mul_assoc,map_smul,smul_eq_mul]
    · rw [zero_mul,zero_mul,map_zero]
  rw [← eq,← hj,← Fintype.card_coe,← Fintype.card_prod]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem formal_piece_bound {w : A → Tag d} (F : A → Matrix O I K)
    {T : Finset (Tag d)} (hw : ∀ a, w a ∈ T) (pos : ∀ a h, 0 < w a h)
    (h : Fin (d-1)) (t : Tag d) :
    (piece w F t).rank * t h ≤ T.card * formalCost w F h := by
  by_cases ht : ∃ a, w a = t
  · obtain ⟨a,rfl⟩ := ht
    refine (Nat.mul_le_mul_right _ (formal_piece_rank F hw pos h (pos a))).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (single_le_sum (f:=fun j => (formalBlock w F h j).rank * j)
      (fun _ _ => Nat.zero_le _) (mem_image_of_mem (fun a => w a h) (mem_univ a)))
  push Not at ht
  simp [piece,ht]

end FourierEndpoint.WireNetwork.Marked
