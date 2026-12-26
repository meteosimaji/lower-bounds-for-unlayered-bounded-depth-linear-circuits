import WirePrice

/-! Keep only steps of length one. The loss at a vertex of height h
is carried by paths using at most h-1 edges. Bound its support even when
the full and the restricted path sums undergo different cancellations. -/
namespace FourierEndpoint.WireNetwork

open Finset

variable {K I O V : Type*} {d : ℕ}

namespace Side

variable [CommRing K] (A : Side K I V)

def adjacent : Side K I V where
  level := A.level
  pos := A.pos
  external v i := if A.level v = 1 then A.external v i else 0
  edge v u := if A.level u + 1 = A.level v then A.edge v u else 0
  earlier v u h := by
    by_cases h' : A.level u + 1 = A.level v
    · omega
    simp [h'] at h

def loss (W : Finset V) (v : V) (i : I) : K :=
  A.signal W v i - A.adjacent.signal W v i

def carry (W : Finset V) (v u : V) : I → K :=
  if A.level u + 1 = A.level v then A.loss W u else A.signal W u

/-- After a full step, only the short paths at the predecessor matter.
After a long step, every path at that predecessor is already short. -/
theorem loss_eq (W : Finset V) (v : V) (i : I) :
    A.loss W v i = (if A.level v = 1 then 0 else A.external v i) +
      ∑ u ∈ W, A.edge v u * A.carry W v u i := by
  rw [loss,A.signal_eq,A.adjacent.signal_eq,add_sub_add_comm,← sum_sub_distrib]
  apply congrArg₂ (· + ·)
  · by_cases h : A.level v = 1 <;> simp [adjacent,h]
  apply sum_congr rfl
  intro u _
  by_cases h : A.level u + 1 = A.level v <;> simp [adjacent,carry,loss,h,mul_sub]

theorem loss_one (W : Finset V) {v : V} (h : A.level v = 1) :
    A.loss W v = 0 := by
  funext i
  rw [loss_eq,ite_eq_left h,zero_add]
  apply sum_eq_zero
  intro u _
  have zero : A.edge v u = 0 := by
    by_contra ne
    have := A.earlier v u ne
    have := A.pos u
    omega
  rw [zero,zero_mul]

variable [DecidableEq K] [Fintype I]

theorem degree_adjacent (U : Finset V) (v : V) :
    A.adjacent.degree U v ≤ A.degree U v := by
  apply Nat.add_le_add
  · apply card_le_card
    intro i hi
    rw [mem_nz] at hi ⊢
    by_contra he
    simp [adjacent,he] at hi
  apply card_le_card
  intro u hu
  obtain ⟨mem,ne⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem,?_⟩
  intro he
  simp [adjacent,he] at ne

theorem nnz_loss_step (W : Finset V) (v : V) :
    nnz (A.loss W v) ≤ nnz (A.external v) + ∑ u ∈ A.parents W v, nnz (A.carry W v u) := by
  apply A.nnz_via
  intro i he
  rw [A.loss_eq,he,ite_self,zero_add]

theorem nnz_loss {U W : Finset V} {D : ℕ} (sub : W ⊆ U)
    (bound : ∀ v ∈ U, A.degree U v ≤ D) {v : V} (hv : v ∈ U) :
    nnz (A.loss W v) ≤ D^(A.level v-1) := by
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    have := A.pos v
    by_cases first : A.level v = 1
    · simp [A.loss_one W first,nnz,nz]
    have pos : 0 < n-1 := by omega
    refine le_trans ?_ (expand_step pos (bound v hv))
    refine A.nnz_step_le sub (bound v hv) _ _ (A.nnz_loss_step W v) ?_
    intro live u hu
    obtain ⟨mem,edge⟩ := mem_filter.mp hu
    have earlier := A.earlier v u edge
    rw [carry]
    split
    · have prev := ih (A.level u) (by omega) (sub mem) rfl
      exact prev.trans (Nat.pow_le_pow_right live (by omega))
    exact (A.nnz_signal sub bound (sub mem)).trans (Nat.pow_le_pow_right live (by omega))

theorem nnz_adjacent {U W : Finset V} {D : ℕ} (sub : W ⊆ U)
    (bound : ∀ v ∈ U, A.degree U v ≤ D) {v : V} (hv : v ∈ U) :
    nnz (A.adjacent.signal W v) ≤ D^A.level v :=
  A.adjacent.nnz_signal sub (fun u hu => (A.degree_adjacent U u).trans (bound u hu)) hv

end Side

namespace Net

variable [CommRing K] (G : Net K I O V d)

/-- Keep just the paths of length d. Used at depth at least two,
so direct wires are discarded. -/
def adjacent : Net K I O V d where
  depth := G.depth
  forward := G.forward.adjacent
  below := G.below
  sink o v := if G.forward.level v + 1 = d then G.sink o v else 0
  direct := 0

theorem backward_adjacent : G.adjacent.backward = G.backward.adjacent := by
  have h₁ : ∀ v, d - G.forward.level v = 1 ↔ G.forward.level v + 1 = d := by
    intro v
    omega
  have h₂ : ∀ v u, d - G.forward.level u + 1 = d - G.forward.level v ↔
      G.forward.level v + 1 = G.forward.level u := by
    intro v u
    have := G.below v
    have := G.below u
    omega
  simp [backward,adjacent,Side.adjacent,h₁,h₂]

variable [DecidableEq V]

/-- The short-path transfer changes by two outer products, according to
whether the portion above the deleted vertex is itself short. -/
theorem short_erase {U : Finset V} {p : V} (hp : p ∈ U) :
    G.transfer U - G.adjacent.transfer U =
      (Matrix.vecMulVec (G.backward.loss U p) (G.forward.signal (U.erase p) p) +
       Matrix.vecMulVec (G.backward.adjacent.signal U p) (G.forward.loss (U.erase p) p)) +
        (G.transfer (U.erase p) - G.adjacent.transfer (U.erase p)) := by
  rw [G.transfer_erase hp,G.adjacent.transfer_erase hp,G.backward_adjacent]
  ext o i
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Side.loss]
  change (_ + _) - (_ * G.forward.adjacent.signal (U.erase p) p i + _) = _
  ring

variable [DecidableEq K] [Fintype I] [Fintype O]

/-- At least one step is saved on one side. Thus every deletion can
be charged at exponent 1/(d-1) for the short-path matrix. -/
theorem short_areas {U : Finset V} {p : V} (hp : p ∈ U)
    (highest : ∀ v ∈ U, G.peak U v ≤ G.peak U p) :
    nnz (G.backward.loss U p) * nnz (G.forward.signal (U.erase p) p) ≤
        G.peak U p ^ (d-1) ∧
      nnz (G.backward.adjacent.signal U p) * nnz (G.forward.loss (U.erase p) p) ≤
        G.peak U p ^ (d-1) := by
  let D := G.peak U p
  have front : ∀ v ∈ U, G.forward.degree U v ≤ D :=
    fun v h => (le_max_left _ _).trans (highest v h)
  have back : ∀ v ∈ U, G.backward.degree U v ≤ D :=
    fun v h => (le_max_right _ _).trans (highest v h)
  have a := G.below p
  have b := G.forward.pos p
  have c : G.backward.level p = d - G.forward.level p := rfl
  constructor
  · refine (Nat.mul_le_mul (G.backward.nnz_loss (Subset.refl U) back hp)
      (G.forward.nnz_signal (erase_subset p U) front hp)).trans ?_
    rw [← pow_add,show G.backward.level p - 1 + G.forward.level p = d-1 by omega]
  refine (Nat.mul_le_mul (G.backward.nnz_adjacent (Subset.refl U) back hp)
    (G.forward.nnz_loss (erase_subset p U) front hp)).trans ?_
  rw [← pow_add,show G.backward.level p + (G.forward.level p-1) = d-1 by omega]

end Net

end FourierEndpoint.WireNetwork
