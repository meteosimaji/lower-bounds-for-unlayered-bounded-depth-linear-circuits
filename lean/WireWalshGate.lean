import WireWalshAgreement

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

variable {T V K : Type} [Field K] {k d : ℕ}

def gate (M : Matrix T T K) (u v : T → K) : Net K T T Unit 2 where
  depth := by decide
  forward := {
    level := fun _ => 1
    pos := fun _ => by decide
    external := Matrix.of fun _ i => v i
    edge := 0
    earlier := by simp }
  below := fun _ => show 1 < 2 from by decide
  sink := Matrix.of fun o _ => u o
  direct := M - Matrix.vecMulVec u v

theorem gate_transfer (M : Matrix T T K) (u v : T → K) :
    (gate M u v).transfer univ = M := by
  ext x y
  simp [Net.transfer]
  rw [Side.signal_eq]
  simp [gate,Matrix.vecMulVec_apply]

variable [DecidableEq K] [Fintype T]

theorem gate_inside (M : Matrix T T K) (u v : T → K) :
    (gate M u v).inside univ = nnz u + nnz v := by
  simp [Net.inside,Net.backward,Side.degree,Side.parents,gate,add_comm]
  rfl

theorem corrections_row (M : Matrix T T K) (u v : T → K) (x : T) :
    nnz ((M - Matrix.vecMulVec u v) x) +
      (univ.filter fun y => M x y = u x * v y).card = Fintype.card T := by
  simp only [nnz,nz,Matrix.sub_apply,Matrix.vecMulVec_apply,ne_eq,sub_eq_zero]
  rw [add_comm,card_filter_add_card_filter_not,card_univ]

theorem corrections_count (M : Matrix T T K) (u v : T → K) :
    (∑ x, nnz ((M - Matrix.vecMulVec u v) x)) + agreement M u v = Fintype.card T ^ 2 := by
  simp only [agreement,← sum_add_distrib,corrections_row,sum_const,card_univ,smul_eq_mul,sq]

theorem single_decomposition (G : Net K T T V d) (U : Finset V) (h : U.card ≤ 1) :
    ∃ u v : T → K,
      G.direct = G.transfer U - Matrix.vecMulVec u v ∧ G.inside U = nnz u + nnz v := by
  by_cases h0 : U.card = 0
  · rw [card_eq_zero.mp h0]
    refine ⟨0,0,?_ ,?_⟩
    · ext
      simp [G.transfer_empty]
    · simp [Net.inside,nnz,nz]
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  have he : G.forward.edge p p = 0 := by
    by_contra hn
    exact (lt_irrefl _) (G.forward.earlier p p hn)
  refine ⟨fun x => G.sink x p, G.forward.external p,?_,?_⟩
  · ext x y
    simp only [Matrix.sub_apply,Net.transfer,Matrix.of_apply,Matrix.vecMulVec_apply,
      sum_singleton]
    rw [Side.signal_eq]
    simp [he]
  · simp [Net.inside,Net.backward,Side.degree,Side.parents,card_filter,he,add_comm]

def target (k : ℕ) : ℕ := 2 * 4^k + ((4^k)^2 - 4^k * 2^k) / 2

def bentGate (k : ℕ) (K : Type) [Field K] :
    Net K (Cube (k+k)) (Cube (k+k)) Unit 2 :=
  gate (had (k+k) K) (phase k K) (phase k K)

omit [DecidableEq K] in
theorem bentGate_transfer (k : ℕ) :
    (bentGate k K).transfer univ = had (k+k) K :=
  gate_transfer _ _ _

theorem bentGate_inside (k : ℕ) : (bentGate k K).inside univ = 2 * 4^k := by
  rw [bentGate,gate_inside,phase_support,two_mul]

theorem bentGate_bypass (h2 : (2:K) ≠ 0) (k : ℕ) :
    (bentGate k K).bypass = ((4^k)^2 - 4^k * 2^k) / 2 := by
  have h := corrections_count (had (k+k) K) (phase k K) (phase k K)
  change (bentGate k K).bypass + _ = _ at h
  rw [card_order] at h
  have he := phase_agreement h2 k
  rw [mul_add,← sq] at he
  omega

theorem bentGate_wires (h2 : (2:K) ≠ 0) (k : ℕ) :
    (bentGate k K).wires univ = target k := by
  rw [Net.wires,bentGate_bypass h2,bentGate_inside,add_comm]
  rfl

theorem single_lower (h2 : (2:K) ≠ 0) (hk : 1 ≤ k)
    (G : Net K (Cube (k+k)) (Cube (k+k)) V d) (U : Finset V)
    (hs : U.card ≤ 1) (hM : G.transfer U = had (k+k) K) :
    target k ≤ G.wires U := by
  obtain ⟨u,v,hg,hi⟩ := single_decomposition G U hs
  rw [hM] at hg
  have hc := corrections_count (had (k+k) K) u v
  rw [← hg,card_order] at hc
  change G.bypass + _ = _ at hc
  have ha := weighted_agreement h2 u v
  rw [← hi] at ha
  have hN : 4 ≤ 4^k := by exact Nat.le_self_pow (by omega) _
  have cap (f : Cube (k+k) → K) : nnz f ≤ 4^k :=
    (card_le_univ (nz f)).trans_eq (card_order k)
  have hi' : G.inside U ≤ 2 * 4^k := by rw [hi,two_mul]; exact Nat.add_le_add (cap _) (cap _)
  have hcost : 2 * ((4^k)^2) + 4 * 4^k ≤ 2 * (G.bypass + G.inside U) + (4^k)^2 + 4^k * 2^k := by
    nlinarith only [hc,ha,hN,hi',Nat.zero_le (2^k)]
  have hsq : 4^k * 2^k ≤ (4^k)^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
  rw [target, Net.wires]
  omega

end FourierEndpoint.WireNetwork.RankOne
