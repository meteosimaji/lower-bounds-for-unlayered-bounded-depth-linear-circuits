import WireFourierRank
import WireTwoVolume

open Finset

namespace FourierEndpoint.WireNetwork

open Marked OAI.LinearAlgebra.FiniteFourier

theorem light_translate {X : Type} [Group X] [Fintype X] (f : X → ℕ) {k : ℕ}
    (hk : k ≤ Fintype.card X) :
    ∃ s : Finset X, s.card = k ∧ Fintype.card X * ∑ x ∈ s, f x ≤ k * ∑ x, f x := by
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s:=univ) (by simpa using hk : k ≤ #univ)
  let s (a : X) := t.map (Equiv.mulRight a).toEmbedding
  have hsum : (∑ a, ∑ x ∈ s a, f x) = k * ∑ x, f x := by
    simp only [s,sum_map,Equiv.coe_toEmbedding]
    rw [sum_comm]
    have he (i : X) : (∑ a, f (Equiv.mulRight a i)) = ∑ x, f x :=
      Equiv.sum_comp (Equiv.mulLeft i) f
    simp only [he,sum_const,ht,smul_eq_mul]
  have h : (∑ a, Fintype.card X * ∑ x ∈ s a, f x) ≤ ∑ _ : X, k * ∑ x, f x := by
    rw [← mul_sum,hsum,sum_const,card_univ,smul_eq_mul]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨s a,(card_map _).trans ht,ha⟩

variable {G K : Type} [AddCommGroup G] [Fintype G] [Field K] [DecidableEq K]

theorem sparse_minor (h : Admissible G K)
    (D M : Matrix (Character G K) G K) (he : D+M = fourierMatrix G K)
    {k : ℕ} (hk : k ≤ Fintype.card G) :
    ∃ b : ℕ, b ≤ Fintype.card G ∧ Fintype.card G * b ≤ k * entries D ∧
      k * (Fintype.card G - b) ≤ Fintype.card G * M.rank := by
  classical
  obtain ⟨s,hk',hp⟩ := light_translate (fun o => nnz (D o))
    (show k ≤ Fintype.card (Character G K) by rwa [card_character _ _ h])
  rw [card_character _ _ h] at hp
  let B := s.biUnion fun o => nz (D o)
  have hc : B.card ≤ ∑ o ∈ s, nnz (D o) := card_biUnion_le
  refine ⟨B.card, card_le_univ _, (Nat.mul_le_mul_left _ hc).trans hp, ?_⟩
  have eq : (fourierMatrix G K).submatrix ((↑) : s → Character G K) ((↑) : ↥Bᶜ → G) =
      M.submatrix ((↑) : s → Character G K) ((↑) : ↥Bᶜ → G) := by
    ext o i
    have hz : D o.val i.val = 0 := by
      by_contra hn
      exact (mem_compl.mp i.property)
        (mem_biUnion.mpr ⟨o.val,o.property,(mem_nz ..).mpr hn⟩)
    simp [← he, hz]
  have hd := character_subrank h s Bᶜ
  rw [eq,hk',card_compl] at hd
  exact hd.trans (Nat.mul_le_mul_left _ (Matrix.rank_submatrix_le _ _ _))

theorem sparse_rigidity (h : Admissible G K)
    (D M : Matrix (Character G K) G K) (he : D+M = fourierMatrix G K)
    (hp : 0 < M.rank) (hr : 2*M.rank ≤ Fintype.card G) :
    Fintype.card G ^ 2 ≤ 4 * M.rank * entries D := by
  obtain ⟨b,hb,hc,hd⟩ := sparse_minor h D M he hr
  rw [mul_assoc, mul_left_comm, mul_comm (Fintype.card G)] at hd
  have ht := Nat.le_of_mul_le_mul_left hd hp
  have hw := Nat.mul_le_mul_left (Fintype.card G) (show Fintype.card G ≤ 2*b by omega)
  nlinarith

end FourierEndpoint.WireNetwork
