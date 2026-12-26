import WireWeighted

/-! Synchronize two networks at equal heights. The active vertices
of the product are the pairs of active vertices at the same level. -/
namespace FourierEndpoint.WireNetwork

open Finset

variable {K I O V J P W : Type*} {d : ℕ} [CommRing K]

theorem Side.signal_first (A : Side K I V) (U : Finset V) (v : V) (i : I)
    (first : A.level v = 1) : A.signal U v i = A.external v i := by
  rw [A.signal_eq, sum_eq_zero, add_zero]
  intro u _
  have zero : A.edge v u = 0 := by
    by_contra ne
    have := A.earlier _ _ ne
    have := A.pos u
    omega
  rw [zero, zero_mul]

namespace Net

variable (G : Net K I O V d) (H : Net K J P W d)

/-- Kronecker product of corresponding families of wires. Inactive
vertices can be retained since the recurrence sums over the active set. -/
def tensor : Net K (I × J) (O × P) (V × W) d where
  depth := G.depth
  forward := {
    level := fun v => G.forward.level v.1
    pos := fun v => G.forward.pos v.1
    external := Matrix.kronecker G.forward.external H.forward.external
    edge := Matrix.kronecker G.forward.edge H.forward.edge
    earlier := fun x y ne => G.forward.earlier _ _
      ((ne_zero_and_ne_zero_of_mul (show G.forward.edge x.1 y.1 *
        H.forward.edge x.2 y.2 ≠ 0 from ne)).1) }
  below := fun v => G.below v.1
  sink := Matrix.kronecker G.sink H.sink
  direct := 0

def pairs (U : Finset V) (T : Finset W) : Finset (V × W) :=
  (U ×ˢ T).filter fun v => G.forward.level v.1 = H.forward.level v.2

theorem tensor_layered (layer : G.Layered) : (G.tensor H).Layered where
  nodirect := rfl
  first := {
    source := by
      rintro ⟨v,w⟩ ⟨i,j⟩ ne
      change G.forward.external v i * H.forward.external w j ≠ 0 at ne
      exact layer.first.source v i (ne_zero_and_ne_zero_of_mul ne).1
    step := by
      rintro ⟨v,w⟩ ⟨x,y⟩ ne
      change G.forward.edge v x * H.forward.edge w y ≠ 0 at ne
      exact layer.first.step v x (ne_zero_and_ne_zero_of_mul ne).1 }
  last := {
    source := by
      rintro ⟨v,w⟩ ⟨o,p⟩ ne
      change G.sink o v * H.sink p w ≠ 0 at ne
      exact layer.last.source v o (ne_zero_and_ne_zero_of_mul ne).1
    step := by
      rintro ⟨v,w⟩ ⟨x,y⟩ ne
      change G.forward.edge x v * H.forward.edge y w ≠ 0 at ne
      exact layer.last.step v x (ne_zero_and_ne_zero_of_mul ne).1 }

theorem signal_tensor (hg : G.Layered) (hh : H.Layered) (U : Finset V) (T : Finset W)
    (v : V) (w : W) (i : I) (j : J) (same : G.forward.level v = H.forward.level w) :
    (G.tensor H).forward.signal (G.pairs H U T) (v,w) (i,j) =
      G.forward.signal U v i * H.forward.signal T w j := by
  induction hn : G.forward.level v using Nat.strong_induction_on generalizing v w with
  | h n ih =>
    by_cases first : G.forward.level v = 1
    · rw [(G.tensor H).forward.signal_first _ (v,w) (i,j) first, G.forward.signal_first U v i first,
        H.forward.signal_first T w j (same.symm.trans first)]
      rfl
    have eg : G.forward.external v i = 0 :=
      by_contra fun ne => first (hg.first.source _ _ ne)
    have eh : H.forward.external w j = 0 :=
      by_contra fun ne => first (same.trans (hh.first.source _ _ ne))
    rw [Side.signal_eq,G.forward.signal_eq U v,H.forward.signal_eq T w]
    have zero : (G.tensor H).forward.external (v,w) (i,j) = 0 :=
      (Matrix.kronecker_apply G.forward.external H.forward.external v w i j).trans
        (by rw [eg,zero_mul])
    rw [zero,eg,eh,zero_add,zero_add,zero_add,sum_mul_sum,← sum_product']
    have matched (x : V) (y : W) (a : G.forward.edge v x ≠ 0) (b : H.forward.edge w y ≠ 0) :
        G.forward.level x = H.forward.level y :=
      Nat.add_right_cancel ((hg.first.step _ _ a).trans (same.trans (hh.first.step _ _ b).symm))
    unfold pairs
    rw [sum_filter_of_ne]
    · apply sum_congr rfl
      rintro ⟨x,y⟩ _
      change (G.forward.edge v x * H.forward.edge w y) *
          (G.tensor H).forward.signal (G.pairs H U T) (x,y) (i,j) =
        (G.forward.edge v x * G.forward.signal U x i) *
          (H.forward.edge w y * H.forward.signal T y j)
      rw [mul_mul_mul_comm (G.forward.edge v x) (G.forward.signal U x i)]
      by_cases ne : G.forward.edge v x * H.forward.edge w y = 0
      · rw [ne,zero_mul,zero_mul]
      obtain ⟨a,b⟩ := ne_zero_and_ne_zero_of_mul ne
      rw [ih _ (hn ▸ G.forward.earlier v x a) x y (matched x y a b) rfl]
    · rintro ⟨x,y⟩ _ ne
      have edge : G.forward.edge v x * H.forward.edge w y ≠ 0 :=
        (ne_zero_and_ne_zero_of_mul ne).1
      exact matched x y (ne_zero_and_ne_zero_of_mul edge).1 (ne_zero_and_ne_zero_of_mul edge).2

theorem transfer_tensor (hg : G.Layered) (hh : H.Layered) (U : Finset V) (T : Finset W) :
    (G.tensor H).transfer (G.pairs H U T) = Matrix.kronecker (G.transfer U) (H.transfer T) := by
  ext ⟨o,p⟩ ⟨i,j⟩
  have matched (v : V) (w : W) (ne : G.sink o v * H.sink p w ≠ 0) :
      G.forward.level v = H.forward.level w := by
    obtain ⟨a,b⟩ := ne_zero_and_ne_zero_of_mul ne
    have a' : d - G.forward.level v = 1 := hg.last.source v o a
    have b' : d - H.forward.level w = 1 := hh.last.source w p b
    omega
  change _ = G.transfer U o i * H.transfer T p j
  simp only [transfer,Matrix.of_apply,hg.nodirect,hh.nodirect,Matrix.zero_apply,zero_add,
    (tensor_layered G H hg).nodirect]
  rw [sum_mul_sum,← sum_product']
  unfold pairs
  rw [sum_filter_of_ne]
  · apply sum_congr rfl
    rintro ⟨v,w⟩ _
    change G.sink o v * H.sink p w * (G.tensor H).forward.signal (G.pairs H U T) (v,w) (i,j) =
      G.sink o v * G.forward.signal U v i * (H.sink p w * H.forward.signal T w j)
    rw [mul_mul_mul_comm (G.sink o v) (G.forward.signal U v i)]
    by_cases ne : G.sink o v * H.sink p w = 0
    · rw [ne,zero_mul,zero_mul]
    rw [G.signal_tensor H hg hh U T v w i j (matched v w ne)]
  · rintro ⟨v,w⟩ _ ne
    exact matched v w (ne_zero_and_ne_zero_of_mul ne).1

variable [DecidableEq K]

theorem nnz_tensor {X Y : Type*} [Fintype X] [Fintype Y] (f : X → K) (g : Y → K) :
    nnz (fun x : X × Y => f x.1 * g x.2) ≤ nnz f * nnz g := by
  unfold nnz
  rw [← card_product]
  apply card_le_card
  rintro ⟨x,y⟩ h
  rw [mem_nz] at h
  change f x * g y ≠ 0 at h
  obtain ⟨a,b⟩ := ne_zero_and_ne_zero_of_mul h
  exact mem_product.mpr ⟨(mem_nz f x).mpr a,(mem_nz g y).mpr b⟩

theorem parents_tensor (U : Finset V) (T : Finset W) (v : V) (w : W) :
    ((G.tensor H).forward.parents (G.pairs H U T) (v,w)).card ≤
      (G.forward.parents U v).card * (H.forward.parents T w).card := by
  rw [← card_product]
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨mem,edge⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp mem).1
  change G.forward.edge v x * H.forward.edge w y ≠ 0 at edge
  obtain ⟨a,b⟩ := ne_zero_and_ne_zero_of_mul edge
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,a⟩,mem_filter.mpr ⟨hy,b⟩⟩

private theorem mul_sum_bound {a b c d p q : ℕ} (h : p ≤ a * c) (k : q ≤ b * d) :
    p + q ≤ (a + b) * (c + d) := by
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

variable [Fintype I] [Fintype J]

theorem degree_tensor (U : Finset V) (T : Finset W) (v : V) (w : W) :
    (G.tensor H).forward.degree (G.pairs H U T) (v,w) ≤
      G.forward.degree U v * H.forward.degree T w :=
  mul_sum_bound (nnz_tensor (G.forward.external v) (H.forward.external w))
    (G.parents_tensor H U T v w)

variable [Fintype O] [Fintype P]

theorem port_tensor (U : Finset V) (T : Finset W) (v : V) (w : W)
    (same : G.forward.level v = H.forward.level w) (k : ℕ) :
    (G.tensor H).port (G.pairs H U T) k (v,w) ≤ G.port U k v * H.port T k w := by
  unfold port
  rw [show (G.tensor H).forward.level (v,w) = G.forward.level v from rfl,← same]
  apply mul_sum_bound
  · split
    · exact G.degree_tensor H U T v w
    simp
  · split
    · exact nnz_tensor (G.backward.external v) (H.backward.external w)
    simp

/-- No division or absence of zero divisors is needed. -/
theorem layer_tensor (U : Finset V) (T : Finset W) (k : ℕ) :
    (G.tensor H).layer (G.pairs H U T) k ≤ G.layer U k * H.layer T k := by
  unfold layer
  rw [sum_mul_sum,← sum_product']
  apply le_trans _ (sum_le_sum_of_subset (show G.pairs H U T ⊆ U ×ˢ T from filter_subset _ _))
  apply sum_le_sum
  rintro ⟨v,w⟩ h
  exact G.port_tensor H U T v w (mem_filter.mp h).2 k

end Net
end FourierEndpoint.WireNetwork
