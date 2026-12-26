import WireQueries

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

variable {K : Type} [Field K]

def binomEval (v : ℕ → K) (r : ℕ) : K :=
  ∑ i ∈ range (r+1), (r.choose i : K) * v i

def binomHead (a : K) (v : ℕ → K) : ℕ → K
  | 0 => a
  | i+1 => v i

theorem binomEval_head (a : K) (v : ℕ → K) (r : ℕ) :
    binomEval (binomHead a v) r = (∑ i ∈ range r, (r.choose (i+1) : K)*v i) + a := by
  rw [binomEval,sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,binomHead]

theorem binomEval_diff (a : K) (v : ℕ → K) (r : ℕ) :
    binomEval (binomHead a v) (r+1) = binomEval (binomHead a v) r + binomEval v r := by
  rw [binomEval_head,binomEval_head,binomEval]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
  rw [sum_range_succ (fun i => (r.choose (i+1) : K)*v i) r,
    Nat.choose_eq_zero_of_lt (show r < r+1 by omega)]
  simp only [Nat.cast_zero,zero_mul]
  ring

theorem binom_band (f : ℕ → K) (m w : ℕ) :
    ∃ v : ℕ → K, (∀ i, w < i → v i = 0) ∧
      ∀ j, j ≤ w → binomEval v (m+j) = f (m+j) := by
  induction w generalizing f with
  | zero =>
    refine ⟨binomHead (f m) 0,?_,?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => rfl
    intro j hj
    rw [show j=0 by omega,Nat.add_zero,binomEval_head]
    simp
  | succ w ih =>
    obtain ⟨v,degree,values⟩ := ih (fun i => f (i+1) - f i)
    let c := f m - ∑ i ∈ range m, (m.choose (i+1) : K)*v i
    refine ⟨binomHead c v,?_,?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => exact degree _ (by omega)
    intro j hj
    induction j with
    | zero =>
      rw [Nat.add_zero,binomEval_head]
      unfold c
      ring
    | succ j prev =>
      rw [← Nat.add_assoc,binomEval_diff,prev (by omega),values j (by omega)]
      ring

theorem binom_tail (f : ℕ → K) (d h : ℕ) :
    ∃ v : ℕ → K, (∀ i, i < h → v i = 0) ∧
      ∀ r, r ≤ d → binomEval v r = if h ≤ r then f r else 0 := by
  induction d with
  | zero =>
    refine ⟨fun i => if h ≤ i then f i else 0,fun i hi => ite_eq_right (by omega),?_⟩
    intro r hr
    rw [show r=0 by omega]
    simp [binomEval]
  | succ d ih =>
    obtain ⟨v,small,values⟩ := ih
    let c := if h ≤ d+1 then f (d+1) - ∑ i ∈ range (d+1), ((d+1).choose i : K)*v i else 0
    let z (i : ℕ) := if i = d+1 then c else v i
    have earlier (r : ℕ) (le : r ≤ d+1) :
        (∑ i ∈ range r, ((d+1).choose i : K)*z i) =
        ∑ i ∈ range r, ((d+1).choose i : K)*v i := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show z i = v i from ite_eq_right (by omega)]
    refine ⟨z,?_,?_⟩
    · intro i hi
      by_cases eq : i = d+1
      · subst i
        simp [z,c,show ¬ h ≤ d+1 by omega]
      simp [z,eq,small i hi]
    intro r hr
    by_cases last : r = d+1
    · subst r
      rw [binomEval,sum_range_succ,earlier _ le_rfl,Nat.choose_self,Nat.cast_one,one_mul,
        show z (d+1) = c from ite_eq_left rfl]
      by_cases active : h ≤ d+1
      · rw [ite_eq_left active]
        unfold c
        rw [ite_eq_left active]
        ring
      rw [ite_eq_right active]
      unfold c
      rw [ite_eq_right active,add_zero]
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [small i (by omega),mul_zero]
    rw [← values r (by omega)]
    unfold binomEval
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show z i = v i from ite_eq_right (by omega)]

theorem binom_decomposition (f : ℕ → K) (d h w : ℕ) (lo : h ≤ d)
    (hi : d ≤ 2*h) (width : 2*h ≤ d+w) :
    ∃ u v z : ℕ → K, (∀ i, w < i → u i = 0) ∧
      (∀ i, i < h → v i = 0) ∧ (∀ i, i < h → z i = 0) ∧
      ∀ r ≤ d, f r = binomEval u r + binomEval v r + binomEval z (d-r) := by
  obtain ⟨u,degree,center⟩ := binom_band f (d-h) w
  obtain ⟨v,low,above⟩ := binom_tail (fun r => f r-binomEval u r) d h
  obtain ⟨z,high,below⟩ := binom_tail (fun r => f (d-r)-binomEval u (d-r)) d h
  refine ⟨u,v,z,degree,low,high,fun r hr => ?_⟩
  rw [above r hr,below (d-r) (by omega),Nat.sub_sub_self hr]
  by_cases inward : d-h ≤ r ∧ r ≤ h
  · have same := center (r-(d-h)) (by omega)
    rw [Nat.add_sub_cancel' inward.1] at same
    simp [same]
  split_ifs <;> first | omega | ring

end FourierEndpoint.WireNetwork.PartialMatch
