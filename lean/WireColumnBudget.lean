import WireMarkedMain

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O A : Type} [Field K] {d : ℕ}

def ColumnBudget (w : A → Tag d) (F : A → Matrix O I K) (h : Fin (d - 1)) (c : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → ℕ) (V : Matrix O J K) (Y : A → Matrix J I K),
    (∑ j, g j) ≤ c ∧ (∀ a, F a = V * Y a) ∧
    ∀ a j o i, V o j * Y a j i ≠ 0 → w a h ≤ g j

variable {w : A → Tag d} {F : A → Matrix O I K} {h : Fin (d - 1)} {c : ℕ}

theorem ColumnBudget.pair {I' O' B : Type} {v : B → Tag d} {G : B → Matrix O' I' K}
    {c' : ℕ} (a : ColumnBudget w F h c) (b : ColumnBudget v G h c') :
    ColumnBudget (pairTag w v) (pairMatrix F G) h (c * c') := by
  obtain ⟨J, _, g, V, Y, hg, hv, hy⟩ := a
  obtain ⟨J', _, g', V', Y', hg', hv', hy'⟩ := b
  refine ⟨J × J', inferInstance, fun j => g j.1 * g' j.2, Matrix.kronecker V V',
    fun u => Matrix.kronecker (Y u.1) (Y' u.2), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, ← sum_mul_sum]
    exact Nat.mul_le_mul hg hg'
  · rintro ⟨x, y⟩
    unfold pairMatrix Matrix.kronecker
    rw [hv, hv', Matrix.mul_kronecker_mul]
  rintro ⟨x, y⟩ ⟨j, k⟩ ⟨o, p⟩ ⟨i, l⟩ ne
  change (V o j * V' p k) * (Y x j i * Y' y k l) ≠ 0 at ne
  rw [mul_mul_mul_comm] at ne
  exact Nat.mul_le_mul (hy x j o i (left_ne_zero_of_mul ne))
    (hy' y k p l (right_ne_zero_of_mul ne))

variable [Fintype I] [Fintype A]

theorem ColumnBudget.piece_rank (cert : ColumnBudget w F h c) (t : Tag d) :
    (piece w F t).rank * t h ≤ c := by
  classical
  obtain ⟨J, _, g, V, Y, hg, hv, hy⟩ := cert
  let good := univ.filter (fun j => t h ≤ g j)
  let L : Matrix O good K := V.submatrix id Subtype.val
  let R : Matrix good I K := Matrix.of fun j i => ∑ a, if w a = t then Y a j.val i else 0
  have eq : piece w F t = L * R := by
    ext o i
    rw [piece, Matrix.sum_apply, Matrix.mul_apply]
    simp only [L, R, Matrix.submatrix_apply, Matrix.of_apply, id_eq, mul_sum]
    rw [sum_comm (s := (univ : Finset ↥good))]
    apply sum_congr rfl
    intro a _
    by_cases e : w a = t
    · simp only [e, ↓reduceIte, hv, Matrix.mul_apply]
      have hsum := sum_attach good (fun j => V o j * Y a j i)
      rw [show good.attach = univ from eq_univ_of_forall (fun j => mem_attach good j)] at hsum
      rw [hsum]
      apply Eq.symm
      apply sum_subset (subset_univ good)
      intro j _ hj
      by_contra ne
      exact hj (mem_filter.mpr ⟨mem_univ _, e ▸ hy a j o i ne⟩)
    simp [e]
  have hr : (piece w F t).rank ≤ good.card := by
    rw [eq, ← Fintype.card_coe]
    exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  calc
    (piece w F t).rank * t h ≤ good.card * t h := Nat.mul_le_mul_right _ hr
    _ = ∑ _j ∈ good, t h := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ good, g j := sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ c := hg

end FourierEndpoint.WireNetwork.Marked
