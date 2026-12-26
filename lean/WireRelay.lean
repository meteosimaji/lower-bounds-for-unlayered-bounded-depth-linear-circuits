import WireAmplify
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Prod

/-! Shared relay chains in depth `d ≥ 3`. Each input `i` gets relays at the
levels `1, …, d-2` and each output `o` relays at the levels `2, …, d-1`.
A wire from `i` to a vertex of level `h ≥ 2` starts at the relay of `i` at
level `h-1`, a wire from a vertex of level `h ≤ d-2` to `o` ends at the
relay of `o` at level `h+1`, and a direct wire from `i` to `o` joins the
relay of `i` at level `d-2` to the relay of `o` at level `d-1`. Every
original wire is rerouted once, and the chains add `(d-2)(|I|+|O|)`
wires. Afterwards every input wire ends at level `1` and every output wire
starts at level `d-1`. -/
namespace FourierEndpoint.WireNetwork.Net
open Finset

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w}
  [CommRing K] [DecidableEq I] [DecidableEq O] {d : ℕ}

abbrev RelayVertex (I O V : Type*) (d : ℕ) := V ⊕ ((I × Fin (d-2)) ⊕ (O × Fin (d-2)))

theorem rif_pos {α : Type*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

theorem rif_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

/-- `∑ ℓ < n, [a = ℓ + k] f ℓ` picks out the term `ℓ = a - k`. -/
theorem sum_fin_ite_eq {M : Type*} [AddCommMonoid M] (n a k : ℕ) (f : ℕ → M) :
    (∑ ℓ : Fin n, if a = ℓ.val + k then f ℓ.val else 0) =
      if k ≤ a ∧ a < n + k then f (a - k) else 0 := by
  by_cases h : k ≤ a ∧ a < n + k
  · rw [rif_pos h, Finset.sum_eq_single ⟨a - k, by omega⟩]
    · rw [rif_pos (by simp; omega)]
    · intro b _ hb
      rw [rif_neg]
      intro e
      exact hb (Fin.ext (by simp; omega))
    · intro hb; exact absurd (mem_univ _) hb
  · rw [rif_neg h]
    apply Finset.sum_eq_zero
    intro b _
    rw [rif_neg]
    omega

theorem sum_fin_ite_const {M : Type*} [AddCommMonoid M] (n a k : ℕ) (c : M) :
    (∑ ℓ : Fin n, if a = ℓ.val + k then c else 0) = if k ≤ a ∧ a < n + k then c else 0 :=
  sum_fin_ite_eq n a k (fun _ => c)

variable (G : Net K I O V d)

def relayLevel : RelayVertex I O V d → ℕ
  | .inl v => G.forward.level v
  | .inr (.inl p) => p.2.val + 1
  | .inr (.inr q) => q.2.val + 2

def relaySource : RelayVertex I O V d → I → K
  | .inl v, i => if G.forward.level v = 1 then G.forward.external v i else 0
  | .inr (.inl p), i => if p.1 = i ∧ p.2.val = 0 then 1 else 0
  | .inr (.inr _), _ => 0

def relayEdge : RelayVertex I O V d → RelayVertex I O V d → K
  | .inl v, .inl u => G.forward.edge v u
  | .inl v, .inr (.inl p) =>
      if G.forward.level v = p.2.val + 2 then G.forward.external v p.1 else 0
  | .inr (.inl p'), .inr (.inl p) => if p'.1 = p.1 ∧ p'.2.val = p.2.val + 1 then 1 else 0
  | .inr (.inr q), .inl v => if G.forward.level v = q.2.val + 1 then G.sink q.1 v else 0
  | .inr (.inr q), .inr (.inl p) =>
      if q.2.val + 3 = d ∧ p.2.val + 3 = d then G.direct q.1 p.1 else 0
  | .inr (.inr q'), .inr (.inr q) => if q'.1 = q.1 ∧ q'.2.val = q.2.val + 1 then 1 else 0
  | _, _ => 0

def relaySink : O → RelayVertex I O V d → K
  | o, .inl v => if G.forward.level v + 1 = d then G.sink o v else 0
  | _, .inr (.inl _) => 0
  | o, .inr (.inr q) => if q.1 = o ∧ q.2.val + 3 = d then 1 else 0

/-- The circuit with shared relay chains. -/
def relay : Net K I O (RelayVertex I O V d) d where
  depth := G.depth
  forward := {
    level := G.relayLevel
    pos := by
      intro x
      rcases x with v|p|q
      · exact G.forward.pos v
      · simp [relayLevel]
      · simp [relayLevel]
    external := G.relaySource
    edge := G.relayEdge
    earlier := by
      intro x y ne
      rcases x with v|p'|q' <;> rcases y with u|p|q <;>
        simp only [relayEdge, relayLevel] at ne ⊢
      · exact G.forward.earlier v u ne
      · split_ifs at ne with h
        · omega
        · exact absurd rfl ne
      · exact absurd rfl ne
      · exact absurd rfl ne
      · split_ifs at ne with h
        · omega
        · exact absurd rfl ne
      · exact absurd rfl ne
      · split_ifs at ne with h
        · omega
        · exact absurd rfl ne
      · split_ifs at ne with h
        · omega
        · exact absurd rfl ne
      · split_ifs at ne with h
        · omega
        · exact absurd rfl ne
  }
  below := by
    intro x
    rcases x with v|p|q
    · exact G.below v
    · have := p.2.isLt; simp only [relayLevel]; omega
    · have := q.2.isLt; simp only [relayLevel]; omega
  sink := G.relaySink
  direct := 0

variable [Fintype I] [Fintype O]

/-- The active vertices: the original ones and all relays. -/
def relayActive (U : Finset V) : Finset (RelayVertex I O V d) := U.disjSum univ

omit [DecidableEq I] [DecidableEq O] in
theorem sum_relayActive {T : Type*} [AddCommMonoid T] (U : Finset V)
    (f : RelayVertex I O V d → T) :
    (∑ x ∈ relayActive (I:=I) (O:=O) (d:=d) U, f x) =
      (∑ v ∈ U, f (.inl v)) + (∑ p : I × Fin (d-2), f (.inr (.inl p))) +
        ∑ q : O × Fin (d-2), f (.inr (.inr q)) := by
  unfold relayActive
  rw [Finset.sum_disjSum, add_assoc]
  congr 1
  exact Fintype.sum_sum_type _

/-- The signals of the relay circuit. -/
def relaySignal (U : Finset V) : RelayVertex I O V d → I → K
  | .inl v, i => G.forward.signal U v i
  | .inr (.inl p), i => if p.1 = i then 1 else 0
  | .inr (.inr q), i => (if q.2.val + 3 = d then G.direct q.1 i else 0) +
      ∑ v ∈ U, (if G.forward.level v ≤ q.2.val + 1 then G.sink q.1 v else 0) *
        G.forward.signal U v i

omit [DecidableEq O] [Fintype O] in
private theorem input_part (v : V) (i : I) :
    (∑ p : I × Fin (d-2),
      (if G.forward.level v = p.2.val + 2 then G.forward.external v p.1 else 0) *
        (if p.1 = i then (1:K) else 0)) =
      if 2 ≤ G.forward.level v ∧ G.forward.level v < d - 2 + 2 then
        G.forward.external v i else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ ℓ : Fin (d-2), (∑ j : I,
      (if G.forward.level v = ℓ.val + 2 then G.forward.external v j else 0) *
        (if j = i then (1:K) else 0)) =
      if G.forward.level v = ℓ.val + 2 then G.forward.external v i else 0 := by
    intro ℓ
    simp [mul_ite]
  simp_rw [this]
  exact sum_fin_ite_eq (d-2) _ 2 (fun _ => G.forward.external v i)

omit [Fintype O] [DecidableEq O] in
private theorem chain_part (j : I) (ℓ : Fin (d-2)) (i : I) :
    (∑ p : I × Fin (d-2),
      (if j = p.1 ∧ ℓ.val = p.2.val + 1 then (1:K) else 0) *
        (if p.1 = i then (1:K) else 0)) =
      if j = i ∧ 1 ≤ ℓ.val then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · have := sum_fin_ite_eq (M := K) (d-2) ℓ.val 1 (fun _ => if j = i then (1:K) else 0)
    simp only [true_and] at this ⊢
    rw [show (∑ x : Fin (d-2), (if ℓ.val = x.val + 1 then (1:K) else 0) *
        (if j = i then 1 else 0)) =
        ∑ x : Fin (d-2), (if ℓ.val = x.val + 1 then (if j = i then (1:K) else 0) else 0) by
      apply sum_congr rfl; intro x _; split_ifs <;> simp]
    rw [this]
    have := ℓ.2
    by_cases h : j = i <;> by_cases h' : 1 ≤ ℓ.val <;> simp [h, h']
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    rw [rif_neg (by rintro ⟨e, _⟩; exact hb e.symm), zero_mul]
  · intro h; exact absurd (mem_univ _) h

omit [Fintype O] [DecidableEq O] in
private theorem direct_part (q : O × Fin (d-2)) (i : I) :
    (∑ p : I × Fin (d-2),
      (if q.2.val + 3 = d ∧ p.2.val + 3 = d then G.direct q.1 p.1 else 0) *
        (if p.1 = i then (1:K) else 0)) =
      if q.2.val + 3 = d then G.direct q.1 i else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_true, mul_one]
    by_cases h : q.2.val + 3 = d
    · rw [rif_pos h, Finset.sum_eq_single ⟨d-3, by omega⟩]
      · simp [h]; omega
      · intro b _ hb; rw [rif_neg]; rintro ⟨_, e⟩; exact hb (Fin.ext (by simp; omega))
      · intro hb; exact absurd (mem_univ _) hb
    · rw [rif_neg h]; apply Finset.sum_eq_zero; intro b _; rw [rif_neg]; rintro ⟨e, _⟩; exact h e
  · intro b _ hb
    apply Finset.sum_eq_zero; intro x _; simp [hb]
  · intro h; exact absurd (mem_univ _) h

omit [Fintype I] in
private theorem out_chain_part (U : Finset V) (q : O × Fin (d-2)) (i : I) :
    (∑ q' : O × Fin (d-2),
      (if q.1 = q'.1 ∧ q.2.val = q'.2.val + 1 then (1:K) else 0) * G.relaySignal U (.inr (.inr q')) i) =
      if 1 ≤ q.2.val then
        ∑ v ∈ U, (if G.forward.level v ≤ q.2.val then G.sink q.1 v else 0) * G.forward.signal U v i
      else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · have key := sum_fin_ite_eq (M := K) (d-2) q.2.val 1 (fun m =>
        (if m + 3 = d then G.direct q.1 i else 0) +
        ∑ v ∈ U, (if G.forward.level v ≤ m + 1 then G.sink q.1 v else 0) * G.forward.signal U v i)
    rw [show (∑ y : Fin (d-2), (if q.1 = q.1 ∧ q.2.val = y.val + 1 then (1:K) else 0) *
        G.relaySignal U (.inr (.inr (q.1, y))) i) =
        ∑ y : Fin (d-2), (if q.2.val = y.val + 1 then
          ((if y.val + 3 = d then G.direct q.1 i else 0) +
          ∑ v ∈ U, (if G.forward.level v ≤ y.val + 1 then G.sink q.1 v else 0) *
            G.forward.signal U v i) else 0) by
      apply sum_congr rfl; intro y _; simp only [true_and, relaySignal]; split_ifs <;> simp]
    rw [key]
    have := q.2.2
    by_cases h : 1 ≤ q.2.val
    · rw [rif_pos ⟨h, by omega⟩, rif_pos h, rif_neg (by omega), zero_add]
      apply sum_congr rfl; intro v _
      rw [show q.2.val - 1 + 1 = q.2.val by omega]
    · rw [rif_neg (by omega), rif_neg h]
  · intro b _ hb
    apply Finset.sum_eq_zero; intro x _
    rw [rif_neg (by rintro ⟨e, _⟩; exact hb e.symm), zero_mul]
  · intro h; exact absurd (mem_univ _) h

omit [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] in
theorem level_range (v : V) : 1 ≤ G.forward.level v ∧ G.forward.level v < d :=
  ⟨G.forward.pos v, G.below v⟩

/-- The relay circuit computes the original signals at the original vertices. -/
theorem relay_signal (hd : 3 ≤ d) (U : Finset V) :
    G.relay.forward.signal (relayActive (I:=I) (O:=O) (d:=d) U) = G.relaySignal U := by
  symm
  apply G.relay.forward.signal_unique
  intro x i
  rw [sum_relayActive]
  rcases x with v|⟨j,ℓ⟩|q
  · change G.forward.signal U v i = G.relaySource (.inl v) i +
      ((∑ u ∈ U, G.relayEdge (.inl v) (.inl u) * G.relaySignal U (.inl u) i) +
      (∑ p : I × Fin (d-2), G.relayEdge (.inl v) (.inr (.inl p)) *
        G.relaySignal U (.inr (.inl p)) i) +
      ∑ q : O × Fin (d-2), G.relayEdge (.inl v) (.inr (.inr q)) *
        G.relaySignal U (.inr (.inr q)) i)
    simp only [relayEdge, relaySignal, relaySource, zero_mul, sum_const_zero, add_zero]
    rw [G.input_part v i, G.forward.signal_eq]
    have := G.level_range v
    by_cases h : G.forward.level v = 1
    · rw [rif_pos h, rif_neg (by omega)]; ring
    · rw [rif_neg h, rif_pos (by omega)]; ring
  · change (if j = i then (1:K) else 0) = G.relaySource (.inr (.inl (j,ℓ))) i +
      ((∑ u ∈ U, G.relayEdge (.inr (.inl (j,ℓ))) (.inl u) * G.relaySignal U (.inl u) i) +
      (∑ p : I × Fin (d-2), G.relayEdge (.inr (.inl (j,ℓ))) (.inr (.inl p)) *
        G.relaySignal U (.inr (.inl p)) i) +
      ∑ q : O × Fin (d-2), G.relayEdge (.inr (.inl (j,ℓ))) (.inr (.inr q)) *
        G.relaySignal U (.inr (.inr q)) i)
    simp only [relayEdge, relaySignal, relaySource, zero_mul, sum_const_zero, zero_add, add_zero]
    rw [chain_part]
    by_cases h : j = i <;> by_cases h' : ℓ.val = 0 <;> simp [h, h']
  · change G.relaySignal U (.inr (.inr q)) i = G.relaySource (.inr (.inr q)) i +
      ((∑ u ∈ U, G.relayEdge (.inr (.inr q)) (.inl u) * G.relaySignal U (.inl u) i) +
      (∑ p : I × Fin (d-2), G.relayEdge (.inr (.inr q)) (.inr (.inl p)) *
        G.relaySignal U (.inr (.inl p)) i) +
      ∑ q' : O × Fin (d-2), G.relayEdge (.inr (.inr q)) (.inr (.inr q')) *
        G.relaySignal U (.inr (.inr q')) i)
    have hc := G.out_chain_part U q i
    simp only [relayEdge] at hc ⊢
    rw [hc]
    simp only [relaySignal, relaySource, zero_add]
    rw [G.direct_part q i]
    have hq := q.2.2
    by_cases h1 : 1 ≤ q.2.val
    · rw [rif_pos h1]
      rw [show (∑ v ∈ U, (if G.forward.level v ≤ q.2.val + 1 then G.sink q.1 v else 0) *
          G.forward.signal U v i) =
          (∑ v ∈ U, (if G.forward.level v = q.2.val + 1 then G.sink q.1 v else 0) *
            G.forward.signal U v i) +
          ∑ v ∈ U, (if G.forward.level v ≤ q.2.val then G.sink q.1 v else 0) *
            G.forward.signal U v i by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
        by_cases a : G.forward.level v = q.2.val + 1
        · rw [rif_pos (by omega), rif_pos a, rif_neg (by omega)]; ring
        · by_cases b : G.forward.level v ≤ q.2.val
          · rw [rif_pos (by omega), rif_neg a, rif_pos b]; ring
          · rw [rif_neg (by omega), rif_neg a, rif_neg b]; ring]
      ring
    · rw [rif_neg h1]
      rw [show (∑ v ∈ U, (if G.forward.level v ≤ q.2.val + 1 then G.sink q.1 v else 0) *
          G.forward.signal U v i) =
          (∑ v ∈ U, (if G.forward.level v = q.2.val + 1 then G.sink q.1 v else 0) *
            G.forward.signal U v i) by
        apply sum_congr rfl; intro v _
        have := G.level_range v
        by_cases a : G.forward.level v = q.2.val + 1
        · rw [rif_pos (by omega), rif_pos a]
        · rw [rif_neg (by omega), rif_neg a]]
      ring

omit [Fintype I] in
private theorem out_last (hd : 3 ≤ d) (U : Finset V) (o : O) (i : I) :
    (∑ q : O × Fin (d-2), (if q.1 = o ∧ q.2.val + 3 = d then (1:K) else 0) *
      G.relaySignal U (.inr (.inr q)) i) =
      G.relaySignal U (.inr (.inr (o, ⟨d-3, by omega⟩))) i := by
  rw [Finset.sum_eq_single (o, ⟨d-3, by omega⟩)]
  · rw [rif_pos (by simp; omega), one_mul]
  · intro b _ hb
    rw [rif_neg, zero_mul]
    rintro ⟨e1, e2⟩
    exact hb (Prod.ext e1 (Fin.ext (by simp; omega)))
  · intro h; exact absurd (mem_univ _) h

/-- The relay circuit computes the same matrix. -/
theorem relay_transfer (hd : 3 ≤ d) (U : Finset V) :
    G.relay.transfer (relayActive (I:=I) (O:=O) (d:=d) U) = G.transfer U := by
  ext o i
  simp only [transfer, Matrix.of_apply, G.relay_signal hd, sum_relayActive]
  change (0:K) + ((∑ v ∈ U, G.relaySink o (.inl v) * G.relaySignal U (.inl v) i) +
      (∑ p : I × Fin (d-2), G.relaySink o (.inr (.inl p)) * G.relaySignal U (.inr (.inl p)) i) +
      ∑ q : O × Fin (d-2), G.relaySink o (.inr (.inr q)) * G.relaySignal U (.inr (.inr q)) i) =
    G.direct o i + ∑ v ∈ U, G.sink o v * G.forward.signal U v i
  simp only [relaySink, zero_mul, sum_const_zero, add_zero, zero_add]
  rw [G.out_last hd U o i]
  simp only [relaySignal]
  rw [rif_pos (by omega)]
  rw [add_comm, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro v _
  have := G.level_range v
  by_cases a : G.forward.level v + 1 = d
  · rw [rif_pos a, rif_neg (by omega)]; ring
  · rw [rif_neg a, rif_pos (by omega)]; ring

section Levels

omit [Fintype I] [Fintype O] in
/-- After rerouting, inputs only feed level `1`. -/
theorem relay_source_level (x : RelayVertex I O V d) (i : I)
    (h : G.relay.forward.external x i ≠ 0) : G.relay.forward.level x = 1 := by
  rcases x with v|⟨j,ℓ⟩|q <;> simp only [relay, relaySource, relayLevel] at h ⊢
  · split_ifs at h with c
    · exact c
    · exact absurd rfl h
  · split_ifs at h with c
    · omega
    · exact absurd rfl h
  · exact absurd rfl h

omit [Fintype I] [Fintype O] in
/-- After rerouting, outputs are only fed from level `d-1`. -/
theorem relay_sink_level (o : O) (x : RelayVertex I O V d)
    (h : G.relay.sink o x ≠ 0) : G.relay.forward.level x + 1 = d := by
  rcases x with v|⟨j,ℓ⟩|q <;> simp only [relay, relaySink, relayLevel] at h ⊢
  · split_ifs at h with c
    · exact c
    · exact absurd rfl h
  · exact absurd rfl h
  · split_ifs at h with c
    · omega
    · exact absurd rfl h

omit [Fintype I] [Fintype O] in
theorem relay_direct : G.relay.direct = 0 := rfl

end Levels

end FourierEndpoint.WireNetwork.Net
