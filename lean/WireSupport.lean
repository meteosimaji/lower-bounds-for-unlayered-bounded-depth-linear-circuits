import WireNetwork

/-! Support and wire accounting for the elimination of one vertex. -/

namespace FourierEndpoint.WireNetwork
open Finset

variable {K I O V : Type*} {d : ℕ}

section Count

variable [Zero K] [DecidableEq K] [Fintype I]

def nz (x : I → K) := univ.filter fun i => x i ≠ 0

def nnz (x : I → K) : ℕ := (nz x).card

theorem mem_nz (x : I → K) (i : I) : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

def Side.parents (A : Side K I V) (U : Finset V) (v : V) : Finset V :=
  U.filter fun u => A.edge v u ≠ 0

def Side.degree (A : Side K I V) (U : Finset V) (v : V) : ℕ :=
  nnz (A.external v) + (A.parents U v).card

theorem Side.degree_mono (A : Side K I V) {U W : Finset V} (sub : W ⊆ U) (v : V) :
    A.degree W v ≤ A.degree U v :=
  Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _

end Count

section Spread

variable [CommRing K] [DecidableEq K] [Fintype I] (A : Side K I V)

/-- Bound the support of any recurrence whose external contribution is
supported inside the incoming source wires. -/
theorem Side.nnz_via (W : Finset V) (v : V) (x : I → K) (prev : V → I → K)
    (hx : ∀ i, A.external v i = 0 → x i = ∑ u ∈ W, A.edge v u * prev u i) :
    nnz x ≤ nnz (A.external v) + ∑ u ∈ A.parents W v, nnz (prev u) := by
  classical
  have inc : nz x ⊆ nz (A.external v) ∪
      (A.parents W v).biUnion (fun u => nz (prev u)) := by
    intro i hi
    rw [mem_nz] at hi
    by_cases he : A.external v i = 0
    · rw [hx i he] at hi
      obtain ⟨u,hu,ne⟩ := exists_ne_zero_of_sum_ne_zero hi
      obtain ⟨hvu,hiu⟩ := ne_zero_and_ne_zero_of_mul ne
      exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hvu⟩,(mem_nz ..).mpr hiu⟩)
    exact mem_union_left _ ((mem_nz ..).mpr he)
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

/-- Cancellations can only shrink the support. -/
theorem Side.nnz_step (W : Finset V) (v : V) :
    nnz (A.signal W v) ≤ nnz (A.external v) + ∑ u ∈ A.parents W v, nnz (A.signal W u) := by
  apply A.nnz_via
  intro i he
  rw [A.signal_eq,he,zero_add]

/-- Uniform expansion at one step, including a network of degree zero. -/
theorem Side.nnz_step_le {U W : Finset V} {v : V} {D s : ℕ}
    (sub : W ⊆ U) (cap : A.degree U v ≤ D) (x : I → K) (prev : V → I → K)
    (step : nnz x ≤ nnz (A.external v) + ∑ u ∈ A.parents W v, nnz (prev u))
    (smaller : 0 < D → ∀ u ∈ A.parents W v, nnz (prev u) ≤ D^s) :
    nnz x ≤ A.degree U v * D^s := by
  have mono := A.degree_mono sub v
  apply step.trans
  by_cases dz : D = 0
  · have dead := mono.trans cap
    unfold Side.degree at dead
    have hp : A.parents W v = ∅ := card_eq_zero.mp (by omega)
    rw [hp,sum_empty]
    omega
  have pos : 0 < D := by omega
  have hsum := sum_le_sum (smaller pos)
  rw [sum_const,smul_eq_mul] at hsum
  calc
    _ ≤ nnz (A.external v) * D^s + (A.parents W v).card * D^s :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)) hsum
    _ ≤ A.degree U v * D^s := by rw [← add_mul]; exact Nat.mul_le_mul_right _ mono

theorem expand_step {b n D : ℕ} (hn : 0 < n) (hb : b ≤ D) :
    b * D^(n-1) ≤ D^n := by
  calc
    _ ≤ D * D^(n-1) := Nat.mul_le_mul_right _ hb
    _ = D^n := by rw [← pow_succ', Nat.sub_add_cancel hn]

/-- Keep the local fan-in in the first step of the count. -/
theorem Side.nnz_signal_local {U W : Finset V} {D : ℕ} (sub : W ⊆ U)
    (bound : ∀ v ∈ U, A.degree U v ≤ D) {v : V} (hv : v ∈ U) :
    nnz (A.signal W v) ≤ A.degree U v * D ^ (A.level v - 1) := by
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    refine A.nnz_step_le sub (bound v hv) _ _ (A.nnz_step W v) ?_
    intro pos u hu
    obtain ⟨mem,edge⟩ := mem_filter.mp hu
    have earlier := A.earlier v u edge
    have e := (ih (A.level u) (by omega) (sub mem) rfl).trans
      (expand_step (A.pos u) (bound u (sub mem)))
    exact e.trans (Nat.pow_le_pow_right pos (by omega))

theorem Side.nnz_signal {U W : Finset V} {D : ℕ} (sub : W ⊆ U)
    (bound : ∀ v ∈ U, A.degree U v ≤ D) {v : V} (hv : v ∈ U) :
    nnz (A.signal W v) ≤ D ^ A.level v :=
  (A.nnz_signal_local sub bound hv).trans (expand_step (A.pos v) (bound v hv))

end Spread

namespace Net

variable [CommRing K] [DecidableEq K] [Fintype I] [Fintype O] (G : Net K I O V d)

/-- Only wires incident to the active interior count here. -/
def inside (U : Finset V) : ℕ :=
  ∑ v ∈ U, (G.forward.degree U v + nnz (G.backward.external v))

def bypass : ℕ := ∑ o, nnz (G.direct o)

def wires (U : Finset V) : ℕ := G.bypass + G.inside U

def peak (U : Finset V) (p : V) : ℕ := max (G.forward.degree U p) (G.backward.degree U p)

def other (U : Finset V) (p : V) : ℕ := min (G.forward.degree U p) (G.backward.degree U p)

variable [DecidableEq V]

/-- Count the incoming wires at the removed vertex and the loss of an
incoming wire at each of its remaining children. -/
theorem inside_erase {U : Finset V} {p : V} (hp : p ∈ U) :
    G.inside U = G.peak U p + G.other U p + G.inside (U.erase p) := by
  have degree (v : V) : G.forward.degree U v + nnz (G.backward.external v) =
      (G.forward.degree (U.erase p) v + nnz (G.backward.external v)) +
        (if G.forward.edge v p ≠ 0 then 1 else 0) := by
    simp only [Side.degree,Side.parents,card_filter]
    rw [← sum_erase_add U (fun u => if G.forward.edge v u ≠ 0 then 1 else 0) hp]
    omega
  have count : (G.backward.parents U p).card =
      ∑ v ∈ U.erase p, if G.forward.edge v p ≠ 0 then 1 else 0 := by
    have diag : G.forward.edge p p = 0 := by
      by_contra ne
      exact (lt_irrefl _) (G.forward.earlier _ _ ne)
    change (U.filter fun v => G.forward.edge v p ≠ 0).card = _
    rw [card_filter,← sum_erase_add _ _ hp, diag]
    simp
  have layer : (∑ v ∈ U.erase p, (G.forward.degree U v + nnz (G.backward.external v))) =
      G.inside (U.erase p) + (G.backward.parents U p).card := by
    simp_rw [degree]
    rw [sum_add_distrib,count]
    rfl
  rw [inside,← add_sum_erase _ _ hp,layer,peak,other]
  have eq : G.backward.degree U p = nnz (G.backward.external p) +
      (G.backward.parents U p).card := rfl
  omega

/-- Charge both local degrees. Each of the two supports expands by at
most the global peak per remaining level. -/
theorem area_le {U : Finset V} {p : V} (hp : p ∈ U)
    (highest : ∀ v ∈ U, G.peak U v ≤ G.peak U p) :
    nnz (G.backward.signal U p) * nnz (G.forward.signal (U.erase p) p) ≤
      G.peak U p ^ (d-1) * G.other U p := by
  let D := G.peak U p
  have front : ∀ v ∈ U, G.forward.degree U v ≤ D :=
    fun v h => (le_max_left _ _).trans (highest v h)
  have back : ∀ v ∈ U, G.backward.degree U v ≤ D :=
    fun v h => (le_max_right _ _).trans (highest v h)
  refine (Nat.mul_le_mul (G.backward.nnz_signal_local (Subset.refl U) back hp)
    (G.forward.nnz_signal_local (erase_subset p U) front hp)).trans ?_
  have depth : (G.backward.level p - 1) + (G.forward.level p - 1) + 1 = d-1 := by
    change d - G.forward.level p - 1 + (G.forward.level p - 1) + 1 = d-1
    have := G.below p
    have := G.forward.pos p
    omega
  have factors : G.backward.degree U p * G.forward.degree U p = G.peak U p * G.other U p := by
    unfold peak other
    rcases le_total (G.forward.degree U p) (G.backward.degree U p) with h|h
    · rw [max_eq_right h, min_eq_left h]
    rw [max_eq_left h,min_eq_right h,mul_comm]
  rw [mul_mul_mul_comm, factors, ← pow_add, ← depth, pow_succ]
  exact le_of_eq (by unfold D; ring)

end Net

end FourierEndpoint.WireNetwork
