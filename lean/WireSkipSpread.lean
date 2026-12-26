import WireSkipCounts

/-! Expansion with separate weighted caps on all wires and nonadjacent
wires. The short signal must use at least one nonadjacent step. -/
namespace FourierEndpoint.WireNetwork
open Finset

variable {K I O V R : Type*} {d : ℕ} [CommRing K] [DecidableEq K]
  [Fintype I] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Side

variable (A : Side K I V)

/-- The unrestricted support bound for a real (or ordered-field) branching cap. -/
theorem nnz_signal_weighted {U W : Finset V} {Q : R} (sub : W ⊆ U)
    (hQ : 1 ≤ Q) (bound : ∀ v ∈ U, (A.degree U v : R) ≤ Q)
    {v : V} (hv : v ∈ U) :
    (nnz (A.signal W v) : R) ≤ Q ^ A.level v := by
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    have nh : 0 < n := hn ▸ A.pos v
    have q0 : 0 ≤ Q := zero_le_one.trans hQ
    let P := Q^(n-1)
    have p0 : 0 ≤ P := pow_nonneg q0 _
    have p1 : 1 ≤ P := by
      unfold P
      exact (show (1:R)=Q^0 by simp).le.trans (pow_le_pow_right₀ hQ (Nat.zero_le _))
    have hp : ∀ u ∈ A.parents W v, (nnz (A.signal W u) : R) ≤ P := by
      intro u hu
      obtain ⟨mem,edge⟩ := mem_filter.mp hu
      have earlier := A.earlier v u edge
      exact (ih (A.level u) (by omega) (sub mem) rfl).trans
        (pow_le_pow_right₀ hQ (by omega))
    have ss : ∑ u ∈ A.parents W v, (nnz (A.signal W u) : R) ≤
        ((A.parents W v).card : R)*P := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hp
    have hd : (A.degree W v : R) ≤ Q :=
      (Nat.cast_le.mpr (A.degree_mono sub v)).trans (bound v hv)
    refine (Nat.cast_le.mpr (A.nnz_step W v)).trans ?_
    rw [Nat.cast_add,Nat.cast_sum]
    calc
      _ ≤ (nnz (A.external v) : R)*P + ((A.parents W v).card : R)*P :=
        add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) p1) ss
      _ = (A.degree W v : R)*P := by rw [degree,Nat.cast_add,add_mul]
      _ ≤ Q*P := mul_le_mul_of_nonneg_right hd p0
      _ = Q^n := by unfold P; rw [← pow_succ',Nat.sub_add_cancel nh]

theorem nnz_adjacent_weighted {U W : Finset V} {Q : R} (sub : W ⊆ U)
    (hQ : 1 ≤ Q) (bound : ∀ v ∈ U, (A.degree U v : R) ≤ Q)
    {v : V} (hv : v ∈ U) : (nnz (A.adjacent.signal W v) : R) ≤ Q^A.level v :=
  A.adjacent.nnz_signal_weighted sub hQ
    (fun u hu => (Nat.cast_le.mpr (A.degree_adjacent U u)).trans (bound u hu)) hv

/-- In the short recurrence only nonadjacent external wires are charged. -/
theorem nnz_loss_step_skip (W : Finset V) (v : V) :
    nnz (A.loss W v) ≤ (if A.level v=1 then 0 else nnz (A.external v)) +
      ∑ u ∈ A.parents W v, nnz (A.carry W v u) := by
  let B : Side K I V := { A with external := fun v i => if A.level v=1 then 0 else A.external v i }
  have step := B.nnz_via W v (A.loss W v) (A.carry W v) (fun i he => by
    rw [A.loss_eq]
    change (if A.level v=1 then 0 else A.external v i) = 0 at he
    rw [he,zero_add])
  have ext : nnz (B.external v) = if A.level v=1 then 0 else nnz (A.external v) := by
    by_cases h : A.level v=1
    · have ez : B.external v = 0 := by funext i; simp [B,h]
      simp [ez,h,nnz,nz]
    · have eq : B.external v = A.external v := by funext i; simp [B,h]
      simp [eq,h]
  rw [ext] at step
  exact step

/-- At level h the short support has at most h-1 places to charge a
nonadjacent step, together with at most h-2 unrestricted steps. -/
theorem nnz_loss_weighted {U W : Finset V} {Q r : R} (sub : W ⊆ U)
    (hQ : 1 ≤ Q) (hr : 0 ≤ r)
    (bound : ∀ v ∈ U, (A.degree U v : R) ≤ Q)
    (skip : ∀ v ∈ U, (A.skipDegree U v : R) ≤ r)
    {v : V} (hv : v ∈ U) :
    (nnz (A.loss W v) : R) ≤ ((A.level v-1 : ℕ) : R)*r*Q^(A.level v-2) := by
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    have nh : 0 < n := hn ▸ A.pos v
    have q0 : 0 ≤ Q := zero_le_one.trans hQ
    by_cases first : A.level v=1
    · have en : n=1 := by omega
      simp [A.loss_one W first,nnz,nz,en]
    have n2 : 2 ≤ n := by omega
    let P := A.parents W v
    let J := P.filter (fun u => A.level u+1=A.level v)
    let L := P.filter (fun u => A.level u+1≠A.level v)
    let ext := if A.level v=1 then 0 else nnz (A.external v)
    let c : R := ((n-2 : ℕ):R)*r*Q^(n-3)
    let b : R := Q^(n-2)
    have c0 : 0 ≤ c := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (pow_nonneg q0 _)
    have b0 : 0 ≤ b := pow_nonneg q0 _
    have b1 : 1 ≤ b := by
      unfold b
      exact (show 1=Q^0 by simp).le.trans (pow_le_pow_right₀ hQ (Nat.zero_le _))
    have jp : ∀ u ∈ J, (nnz (A.carry W v u):R) ≤ c := by
      intro u hu
      obtain ⟨hu,hstep⟩ := mem_filter.mp hu
      obtain ⟨mem,edge⟩ := mem_filter.mp hu
      have earlier := A.earlier v u edge
      have prev := ih (A.level u) (by omega) (sub mem) rfl
      have h1 : A.level u-1=n-2 := by omega
      have h2 : A.level u-2=n-3 := by omega
      rw [carry,ite_eq_left hstep]
      simpa only [c,h1,h2] using prev
    have lp : ∀ u ∈ L, (nnz (A.carry W v u):R) ≤ b := by
      intro u hu
      obtain ⟨hu,hstep⟩ := mem_filter.mp hu
      obtain ⟨mem,edge⟩ := mem_filter.mp hu
      have earlier := A.earlier v u edge
      rw [carry,ite_eq_right hstep]
      exact (A.nnz_signal_weighted sub hQ bound (sub mem)).trans
        (pow_le_pow_right₀ hQ (by omega))
    have sj : ∑ u ∈ J, (nnz (A.carry W v u):R) ≤ (J.card:R)*c := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum jp
    have sl : ∑ u ∈ L, (nnz (A.carry W v u):R) ≤ (L.card:R)*b := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum lp
    have parts : ∑ u ∈ P, (nnz (A.carry W v u):R) =
        (∑ u ∈ J, (nnz (A.carry W v u):R)) + ∑ u ∈ L, (nnz (A.carry W v u):R) := by
      unfold J L
      exact (sum_filter_add_sum_filter_not P (fun u => A.level u+1=A.level v) _).symm
    have jcap : (J.card:R) ≤ Q := by
      have inc : J ⊆ P := filter_subset _ _
      have h : J.card≤A.degree W v := (card_le_card inc).trans (by
        change P.card ≤ nnz (A.external v)+P.card
        omega)
      exact ((Nat.cast_le.mpr h).trans (Nat.cast_le.mpr (A.degree_mono sub v))).trans (bound v hv)
    have exl : ext+L.card=A.skipDegree W v := by
      rw [A.skipDegree_eq]
      unfold ext L P parents
      rw [filter_filter]
    have lcap : (ext:R)+(L.card:R) ≤ r := by
      rw [← Nat.cast_add,exl]
      exact (Nat.cast_le.mpr (A.skipDegree_mono sub v)).trans (skip v hv)
    have qc : Q*c = ((n-2 : ℕ):R)*r*Q^(n-2) := by
      by_cases h : n=2
      · simp [c,h]
      · unfold c
        rw [show n-2=(n-3)+1 by omega,pow_succ]
        ring
    refine (Nat.cast_le.mpr (A.nnz_loss_step_skip W v)).trans ?_
    rw [Nat.cast_add,Nat.cast_sum]
    change (ext:R)+ ∑ u ∈ P,(nnz (A.carry W v u):R) ≤ _
    rw [parts]
    calc
      _ ≤ (ext:R)*b + ((J.card:R)*c+(L.card:R)*b) :=
        add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) b1) (add_le_add sj sl)
      _ = (J.card:R)*c + ((ext:R)+(L.card:R))*b := by ring
      _ ≤ Q*c+r*b := add_le_add (mul_le_mul_of_nonneg_right jcap c0) (mul_le_mul_of_nonneg_right lcap b0)
      _ = _ := by
        rw [qc]
        unfold b
        have eq : ((n-1:ℕ):R) = ((n-2:ℕ):R)+1 := by
          rw [show n-1=(n-2)+1 by omega,Nat.cast_add,Nat.cast_one]
        rw [eq]
        ring

end Side

namespace Net
variable [Fintype O] [DecidableEq V] (G : Net K I O V d)

/-- Each of the two short-path terms loses at least one step, with
separate real caps on the total degree and the nonadjacent degree. -/
theorem short_areas_weighted {U : Finset V} {p : V} (hp : p ∈ U) (hd : 3≤d)
    {Q r : R} (hQ : 1≤Q) (hr : 0≤r)
    (front : ∀ v∈U,(G.forward.degree U v:R)≤Q)
    (back : ∀ v∈U,(G.backward.degree U v:R)≤Q)
    (frontSkip : ∀ v∈U,(G.forward.skipDegree U v:R)≤r)
    (backSkip : ∀ v∈U,(G.backward.skipDegree U v:R)≤r) :
    (nnz (G.backward.loss U p):R)*nnz (G.forward.signal (U.erase p) p) ≤
        ((d-2:ℕ):R)*r*Q^(d-2) ∧
      (nnz (G.backward.adjacent.signal U p):R)*nnz (G.forward.loss (U.erase p) p) ≤
        ((d-2:ℕ):R)*r*Q^(d-2) := by
  have a := G.below p
  have b := G.forward.pos p
  have c : G.backward.level p = d-G.forward.level p := rfl
  have q0 : 0≤Q := zero_le_one.trans hQ
  have ff := G.forward.nnz_signal_weighted (erase_subset p U) hQ front hp
  have bb := G.backward.nnz_adjacent_weighted (Subset.refl U) hQ back hp
  have bl := G.backward.nnz_loss_weighted (Subset.refl U) hQ hr back backSkip hp
  have fl := G.forward.nnz_loss_weighted (erase_subset p U) hQ hr front frontSkip hp
  constructor
  · refine (mul_le_mul bl ff (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (pow_nonneg q0 _))).trans ?_
    by_cases h : G.backward.level p=1
    · simpa [h] using mul_nonneg (mul_nonneg (Nat.cast_nonneg (d-2)) hr) (pow_nonneg q0 (d-2))
    calc
      _ = ((G.backward.level p-1:ℕ):R)*r*Q^(d-2) := by
        rw [mul_assoc,← pow_add,show G.backward.level p-2+G.forward.level p=d-2 by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr) (pow_nonneg q0 _)
  · refine (mul_le_mul bb fl (Nat.cast_nonneg _) (pow_nonneg q0 _)).trans ?_
    by_cases h : G.forward.level p=1
    · simpa [h] using mul_nonneg (mul_nonneg (Nat.cast_nonneg (d-2)) hr) (pow_nonneg q0 (d-2))
    calc
      _ = ((G.forward.level p-1:ℕ):R)*r*Q^(d-2) := by
        rw [mul_comm (Q^G.backward.level p),mul_assoc,← pow_add,show G.forward.level p-2+G.backward.level p=d-2 by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr) (pow_nonneg q0 _)

end Net
end FourierEndpoint.WireNetwork
