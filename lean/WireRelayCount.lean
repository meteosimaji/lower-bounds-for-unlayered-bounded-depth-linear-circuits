import WireRelay

/-! Wire count of the relay circuit. -/
namespace FourierEndpoint.WireNetwork.Net
open Finset

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w}
  [CommRing K] [DecidableEq I] [DecidableEq O] {d : ℕ}
variable (G : Net K I O V d) [Fintype I] [Fintype O]

section Count
variable [DecidableEq K] [Nontrivial K]

omit [CommRing K] in
theorem cnt (c : Prop) [Decidable c] {R : Type*} [Zero R] [DecidableEq R] (a : R) :
    (if ¬ (if c then a else 0) = 0 then (1:ℕ) else 0) = if c then (if ¬ a = 0 then 1 else 0) else 0 := by
  by_cases h : c <;> simp [h]

private theorem sum_if {X : Type*} (S : Finset X) (c : Prop) [Decidable c] (f : X → ℕ) :
    (∑ x ∈ S, if c then f x else 0) = if c then ∑ x ∈ S, f x else 0 := by
  by_cases h : c <;> simp [h]

omit [Nontrivial K] in
private theorem nnz_count {X : Type*} [Fintype X] (x : X → K) :
    nnz x = ∑ i, if ¬ x i = 0 then 1 else 0 := by
  unfold nnz nz; rw [card_filter]

private theorem card_count {X : Type*} (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ x ∈ S, if P x then 1 else 0 := card_filter _ _

private theorem fin_last {M : Type*} [AddCommMonoid M] (n e : ℕ) (he : e < n) (X : M) :
    (∑ ℓ : Fin n, if ℓ.val = e then X else 0) = X := by
  rw [Finset.sum_eq_single ⟨e, he⟩]
  · simp
  · intro b _ hb; rw [rif_neg]; intro h; exact hb (Fin.ext h)
  · intro h; exact absurd (mem_univ _) h

private theorem fin_pos (n : ℕ) : (∑ ℓ : Fin n, if 1 ≤ ℓ.val then 1 else 0) = n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if 1 ≤ m then 1 else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases n with _|n
    · simp
    · simp

theorem count_congr {X : Type*} (S : Finset X) (P Q : X → Prop) {_ : DecidablePred P}
    {_ : DecidablePred Q} (h : ∀ x, P x ↔ Q x) :
    (∑ x ∈ S, if P x then 1 else 0) = ∑ x ∈ S, if Q x then (1:ℕ) else 0 := by
  apply sum_congr rfl
  intro x _
  by_cases hp : P x
  · rw [rif_pos hp, rif_pos ((h x).mp hp)]
  · rw [rif_neg hp, rif_neg (fun hq => hp ((h x).mpr hq))]

omit [Nontrivial K] in
theorem relay_degree_orig (U : Finset V) (v : V) :
    G.relay.forward.degree (relayActive (I:=I) (O:=O) (d:=d) U) (.inl v) =
      G.forward.degree U v := by
  unfold Side.degree Side.parents nnz nz
  simp only [card_filter, sum_relayActive]
  simp only [relay, relaySource, relayEdge, ne_eq, ite_eq_right_iff, Classical.not_imp,
    not_true_eq_false, ite_false, sum_const_zero, add_zero]
  simp only [ite_and]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sum_if]
  generalize hc : (∑ x : I, if ¬G.forward.external v x = 0 then 1 else 0) = c
  simp only [hc]
  have := G.level_range v
  generalize G.forward.level v = l at *
  simp only [sum_fin_ite_const]
  split_ifs <;> first | omega | (simp only [zero_add, add_zero]; first | (congr 1; done) | (rw [add_comm]; congr 1))

theorem relay_degree_input (U : Finset V) (p : I × Fin (d-2)) :
    G.relay.forward.degree (relayActive (I:=I) (O:=O) (d:=d) U) (.inr (.inl p)) = 1 := by
  rcases p with ⟨j, ℓ⟩
  unfold Side.degree Side.parents nnz nz
  simp only [card_filter, sum_relayActive]
  simp only [relay, relaySource, relayEdge, ne_eq, ite_eq_right_iff, Classical.not_imp,
    not_true_eq_false, ite_false, sum_const_zero, add_zero, zero_add, one_ne_zero,
    imp_false, not_not, ite_and]
  rw [Fintype.sum_prod_type]
  simp only [sum_if, Finset.sum_ite_eq, mem_univ, ite_true, sum_fin_ite_const]
  have := ℓ.2
  split_ifs <;> omega

theorem sum_fin_ite_const' {M : Type*} [AddCommMonoid M] (n a k : ℕ) (c : M) :
    (∑ ℓ : Fin n, if ℓ.val + k = a then c else 0) = if k ≤ a ∧ a < n + k then c else 0 := by
  rw [← sum_fin_ite_const n a k c]
  apply sum_congr rfl; intro ℓ _
  by_cases h : ℓ.val + k = a
  · rw [rif_pos h, rif_pos h.symm]
  · rw [rif_neg h, rif_neg (fun e => h e.symm)]

theorem relay_degree_output (U : Finset V) (q : O × Fin (d-2)) :
    G.relay.forward.degree (relayActive (I:=I) (O:=O) (d:=d) U) (.inr (.inr q)) =
      (∑ v ∈ U, if G.forward.level v = q.2.val + 1 then
        (if ¬ G.sink q.1 v = 0 then 1 else 0) else 0) +
      (if q.2.val + 3 = d then ∑ i, (if ¬ G.direct q.1 i = 0 then 1 else 0) else 0) +
      (if 1 ≤ q.2.val then 1 else 0) := by
  rcases q with ⟨o, ℓ⟩
  have hl := ℓ.2
  unfold Side.degree Side.parents nnz nz
  simp only [card_filter, sum_relayActive]
  simp only [relay, relaySource, relayEdge, ne_eq, ite_eq_right_iff, Classical.not_imp,
    not_true_eq_false, ite_false, sum_const_zero, zero_add, one_ne_zero, imp_false, not_not,
    ite_and]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_if, Finset.sum_ite_eq, mem_univ, ite_true]
  rw [Finset.sum_comm (s := (univ : Finset I))]
  simp only [sum_if, sum_fin_ite_const]
  have e1 : (if 3 ≤ d ∧ d < d - 2 + 3 then
      ∑ x : I, (if ¬ G.direct o x = 0 then 1 else 0) else 0) =
      ∑ x : I, (if ¬ G.direct o x = 0 then 1 else 0) := by
    rw [rif_pos ⟨by omega, by omega⟩]
  generalize hc : (∑ x : I, if ¬ G.direct o x = 0 then 1 else 0) = c
  simp only [hc, sum_fin_ite_const']
  split_ifs <;> omega

omit [Fintype I] [Nontrivial K] in
theorem relay_sinkcol_orig (v : V) :
    nnz (G.relay.backward.external (.inl v)) =
      if G.forward.level v + 1 = d then nnz (G.backward.external v) else 0 := by
  change nnz (fun o => G.relaySink o (.inl v)) = _
  simp only [relaySink]
  by_cases h : G.forward.level v + 1 = d
  · simp only [h, ite_true]; rfl
  · simp [h, nnz, nz]

omit [Fintype I] [Nontrivial K] in
theorem relay_sinkcol_input (p : I × Fin (d-2)) :
    nnz (G.relay.backward.external (.inr (.inl p))) = 0 := by
  change nnz (fun o => G.relaySink o (.inr (.inl p))) = 0
  simp [relaySink, nnz, nz]

omit [Fintype I] in
theorem relay_sinkcol_output (q : O × Fin (d-2)) :
    nnz (G.relay.backward.external (.inr (.inr q))) = if q.2.val + 3 = d then 1 else 0 := by
  change nnz (fun o => G.relaySink o (.inr (.inr q))) = _
  rw [nnz_count]
  simp only [relaySink, cnt, ite_and, one_ne_zero, not_false_eq_true, ite_true]
  by_cases h : q.2.val + 3 = d <;> simp [h]

/-- The chains add `(d-2)(|I|+|O|)` wires; every original wire is kept. -/
theorem relay_wires (hd : 3 ≤ d) (U : Finset V) :
    G.relay.wires (relayActive (I:=I) (O:=O) (d:=d) U) =
      G.wires U + (d-2) * (Fintype.card I + Fintype.card O) := by
  have hA : (∑ q : O × Fin (d-2), ∑ v ∈ U, if G.forward.level v = q.2.val + 1 then
      (if ¬ G.sink q.1 v = 0 then 1 else 0) else 0) =
      ∑ v ∈ U, if G.forward.level v + 1 = d then 0 else nnz (G.backward.external v) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    have step : ∀ o : O, (∑ y : Fin (d-2), ∑ v ∈ U, if G.forward.level v = y.val + 1 then
        (if ¬ G.sink o v = 0 then 1 else 0) else 0) =
        ∑ v ∈ U, if G.forward.level v + 1 = d then 0 else (if ¬ G.sink o v = 0 then 1 else 0) := by
      intro o
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro v _
      generalize (if ¬ G.sink o v = 0 then 1 else 0) = c
      simp only [sum_fin_ite_const]
      have := G.level_range v
      split_ifs <;> omega
    simp only [step]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro v _
    split_ifs
    · simp
    · rw [nnz_count]; rfl
  have hB : (∑ q : O × Fin (d-2), if q.2.val + 3 = d then
      ∑ i, (if ¬ G.direct q.1 i = 0 then 1 else 0) else 0) = ∑ o, nnz (G.direct o) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    apply sum_congr rfl; intro o _
    rw [nnz_count]
    generalize hc : (∑ i, if ¬ G.direct o i = 0 then 1 else 0) = c
    simp only [hc]
    simp only [sum_fin_ite_const']
    rw [rif_pos ⟨by omega, by omega⟩]
  have hC : (∑ q : O × Fin (d-2), if 1 ≤ q.2.val then 1 else 0) = Fintype.card O * (d-3) := by
    rw [Fintype.sum_prod_type]
    simp only [fin_pos, sum_const, card_univ, smul_eq_mul]
    rw [show d - 2 - 1 = d - 3 by omega]
  have hD : (∑ q : O × Fin (d-2), if q.2.val + 3 = d then 1 else 0) = Fintype.card O := by
    rw [Fintype.sum_prod_type]
    simp only [sum_fin_ite_const', sum_const, card_univ, smul_eq_mul]
    rw [rif_pos ⟨by omega, by omega⟩, mul_one]
  have hE : (∑ _p : I × Fin (d-2), 1) = Fintype.card I * (d-2) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hF : (∑ v ∈ U, if G.forward.level v + 1 = d then nnz (G.backward.external v) else 0) +
      (∑ v ∈ U, if G.forward.level v + 1 = d then 0 else nnz (G.backward.external v)) =
      ∑ v ∈ U, nnz (G.backward.external v) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _; split_ifs <;> simp
  unfold wires inside bypass
  rw [sum_relayActive]
  have h0 : ∑ o : O, nnz (G.relay.direct o) = 0 := by simp [relay, nnz, nz]
  rw [h0]
  simp only [relay_degree_orig, relay_degree_input, relay_degree_output, relay_sinkcol_orig,
    relay_sinkcol_input, relay_sinkcol_output, add_zero, zero_add, sum_add_distrib]
  rw [hA, hB, hC, hD, hE, ← hF]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
  simp only [show e + 3 - 3 = e by omega, show e + 3 - 2 = e + 1 by omega]
  ring

end Count

end FourierEndpoint.WireNetwork.Net
