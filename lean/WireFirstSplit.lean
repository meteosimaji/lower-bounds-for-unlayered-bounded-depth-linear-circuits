import WireShort

namespace FourierEndpoint.WireNetwork
open Finset
variable {K I O V : Type*} {d : ℕ}
namespace Side
variable [CommRing K] (A : Side K I V)

/-- Delete edges which strictly cross the required level. -/
def cut (h : ℕ) : Side K I V where
  level := A.level
  pos := A.pos
  external v i := if h < A.level v then 0 else A.external v i
  edge v u := if A.level u < h ∧ h < A.level v then 0 else A.edge v u
  earlier v u ne := by
    apply A.earlier
    intro hz
    simp [hz] at ne

theorem signal_omit_le (U : Finset V) (h : ℕ) (v : V) (i : I)
    (hv : A.level v ≤ h) :
    A.signal (U.filter fun u => A.level u ≠ h) v i = A.signal U v i := by
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    rw [A.signal_eq, A.signal_eq, sum_filter]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro u _
    by_cases he : A.edge v u = 0
    · simp [he]
    have hu := A.earlier v u he
    have hlu : A.level u < h := by omega
    rw [ite_eq_left (ne_of_lt hlu), ih (A.level u) (by omega) u (by omega) rfl]

theorem signal_cut_le (U : Finset V) (h : ℕ) (v : V) (i : I)
    (hv : A.level v ≤ h) :
    (A.cut h).signal U v i = A.signal U v i := by
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    rw [(A.cut h).signal_eq, A.signal_eq]
    change (if h < A.level v then 0 else A.external v i) + _ = _
    rw [ite_eq_right (by omega)]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro u _
    change (if A.level u < h ∧ h < A.level v then 0 else A.edge v u) * _ = _
    rw [ite_eq_right (by omega)]
    by_cases he : A.edge v u = 0
    · simp [he]
    have hu := A.earlier v u he
    rw [ih (A.level u) (by omega) u (by omega) rfl]

theorem signal_cut_gt (U : Finset V) (h : ℕ) (v : V) (i : I)
    (hv : h < A.level v) :
    A.signal U v i = (A.cut h).signal U v i +
      A.signal (U.filter fun u => A.level u ≠ h) v i := by
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    rw [A.signal_eq U v i, (A.cut h).signal_eq U v i,
      A.signal_eq (U.filter _) v i, sum_filter]
    change _ = ((if h < A.level v then 0 else A.external v i) + _) + _
    rw [ite_eq_left hv, zero_add]
    have hh :
        (∑ u ∈ U, A.edge v u * A.signal U u i) =
        (∑ u ∈ U, (if A.level u < h ∧ h < A.level v then 0 else A.edge v u) *
          (A.cut h).signal U u i) +
        (∑ u ∈ U, if A.level u ≠ h then
          A.edge v u * A.signal (U.filter fun u => A.level u ≠ h) u i else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      by_cases he : A.edge v u = 0
      · simp [he]
      have hu := A.earlier v u he
      rcases lt_trichotomy (A.level u) h with hlu|hlu|hlu
      · simp [hlu, hv, ne_of_lt hlu, A.signal_omit_le U h u i (by omega)]
      · simp [hlu, A.signal_cut_le U h u i (by omega)]
      · rw [ih (A.level u) (by omega) u hlu rfl, mul_add]
        simp [not_lt.mpr (le_of_lt hlu), ne_of_gt hlu]
    rw [hh]
    simp only [cut]
    ring

end Side
namespace Net
variable [CommRing K] (G : Net K I O V d)

def cut (h : ℕ) : Net K I O V d where
  depth := G.depth
  forward := G.forward.cut h
  below := G.below
  sink o v := if G.forward.level v < h then 0 else G.sink o v
  direct := 0

/-- Every path either visits level h or avoids it, with no reliance on
cancellation-free coefficients. -/
theorem transfer_cut_split (U : Finset V) (h : ℕ) :
    G.transfer U = (G.cut h).transfer U +
      G.transfer (U.filter fun u => G.forward.level u ≠ h) := by
  ext o i
  simp only [transfer, Matrix.of_apply, Matrix.add_apply, cut, Matrix.zero_apply, zero_add, sum_filter]
  have H :
      (∑ v ∈ U, G.sink o v * G.forward.signal U v i) =
      (∑ v ∈ U, (if G.forward.level v < h then 0 else G.sink o v) *
        (G.forward.cut h).signal U v i) +
      (∑ v ∈ U, if G.forward.level v ≠ h then
        G.sink o v * G.forward.signal (U.filter fun u => G.forward.level u ≠ h) v i else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rcases lt_trichotomy (G.forward.level v) h with hv|hv|hv
    · simp [hv, ne_of_lt hv, G.forward.signal_omit_le U h v i (by omega)]
    · simp [hv, G.forward.signal_cut_le U h v i (by omega)]
    · rw [G.forward.signal_cut_gt U h v i hv, mul_add]
      simp [not_lt.mpr (le_of_lt hv), ne_of_gt hv]
  rw [H]
  ring

/-- Successive required levels 1,...,n. -/
def requireThrough (G : Net K I O V d) : ℕ → Net K I O V d
  | 0 => G
  | n+1 => (requireThrough G n).cut (n+1)

@[simp] theorem requireThrough_level (n : ℕ) (v : V) :
    (G.requireThrough n).forward.level v = G.forward.level v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem transfer_first_split (U : Finset V) (n : ℕ) :
    G.transfer U = (G.requireThrough n).transfer U +
      ∑ k ∈ range n, (G.requireThrough k).transfer
        (U.filter fun v => G.forward.level v ≠ k+1) := by
  induction n with
  | zero => simp [requireThrough]
  | succ n ih =>
    rw [ih, sum_range_succ]
    have step := (G.requireThrough n).transfer_cut_split U (n+1)
    simp only [requireThrough_level] at step
    change (G.requireThrough n).transfer U + _ =
      ((G.requireThrough n).cut (n+1)).transfer U + (_ + _)
    rw [step]
    ac_rfl

theorem requireThrough_external (n : ℕ) (v : V) (i : I) :
    (G.requireThrough n).forward.external v i =
      if n=0 ∨ G.forward.level v = 1 then G.forward.external v i else 0 := by
  induction n with
  | zero => simp [requireThrough]
  | succ n ih =>
    change (if n+1 < (G.requireThrough n).forward.level v then 0 else
      (G.requireThrough n).forward.external v i) = _
    rw [requireThrough_level,ih]
    have pos := G.forward.pos v
    split_ifs <;> simp_all
    all_goals omega

theorem requireThrough_edge (n : ℕ) (v u : V) :
    (G.requireThrough n).forward.edge v u =
      if n ≤ G.forward.level u ∨ G.forward.level v ≤ G.forward.level u + 1
      then G.forward.edge v u else 0 := by
  induction n with
  | zero => simp [requireThrough]
  | succ n ih =>
    change (if (G.requireThrough n).forward.level u < n+1 ∧
      n+1 < (G.requireThrough n).forward.level v then 0 else
      (G.requireThrough n).forward.edge v u) = _
    rw [requireThrough_level,requireThrough_level,ih]
    by_cases hc : G.forward.level u < n+1 ∧ n+1 < G.forward.level v
    · rw [ite_eq_left hc, ite_eq_right (by omega)]
    · rw [ite_eq_right hc]
      by_cases he : n ≤ G.forward.level u ∨ G.forward.level v ≤ G.forward.level u+1
      · rw [ite_eq_left he, ite_eq_left (by omega)]
      · rw [ite_eq_right he, ite_eq_right (by omega)]

theorem requireThrough_sink (n : ℕ) (o : O) (v : V) :
    (G.requireThrough n).sink o v =
      if n ≤ G.forward.level v then G.sink o v else 0 := by
  induction n with
  | zero => simp [requireThrough]
  | succ n ih =>
    change (if (G.requireThrough n).forward.level v < n+1 then 0 else
      (G.requireThrough n).sink o v) = _
    rw [requireThrough_level,ih]
    split_ifs <;> simp_all
    all_goals omega

theorem requireThrough_adjacent (U : Finset V) (hd : 2 ≤ d) :
    (G.requireThrough (d-1)).transfer U = G.adjacent.transfer U := by
  have ex (v : V) (i : I) :
      (G.requireThrough (d-1)).forward.external v i = G.adjacent.forward.external v i := by
    rw [G.requireThrough_external]
    simp [Net.adjacent,Side.adjacent,show d-1 ≠ 0 by omega]
  have ed (v u : V) :
      (G.requireThrough (d-1)).forward.edge v u = G.adjacent.forward.edge v u := by
    rw [G.requireThrough_edge]
    change _ = if G.forward.level u+1 = G.forward.level v then G.forward.edge v u else 0
    have bv := G.below v
    have bu := G.below u
    by_cases hz : G.forward.edge v u = 0
    · simp [hz]
    have he := G.forward.earlier v u hz
    split_ifs <;> simp_all
    all_goals omega
  have sig : (G.requireThrough (d-1)).forward.signal U = G.adjacent.forward.signal U := by
    apply G.adjacent.forward.signal_unique
    intro v i
    rw [(G.requireThrough (d-1)).forward.signal_eq,ex]
    simp_rw [ed]
  have si (o : O) (v : V) :
      (G.requireThrough (d-1)).sink o v = G.adjacent.sink o v := by
    rw [G.requireThrough_sink]
    change _ = if G.forward.level v + 1 = d then G.sink o v else 0
    have bv := G.below v
    split_ifs <;> simp_all
    all_goals omega
  have di : (G.requireThrough (d-1)).direct = G.adjacent.direct := by
    obtain ⟨k, hk⟩ : ∃ k, d-1=k+1 := ⟨d-2,by omega⟩
    rw [hk]
    rfl
  ext o i
  simp only [transfer, Matrix.of_apply, di, si, sig]

/-- Partition into the full-length transfer and the first absent level. -/
theorem transfer_adjacent_first_missing (U : Finset V) (hd : 2 ≤ d) :
    G.transfer U = G.adjacent.transfer U +
      ∑ k ∈ range (d-1), (G.requireThrough k).transfer
        (U.filter fun v => G.forward.level v ≠ k+1) := by
  rw [G.transfer_first_split U (d-1), G.requireThrough_adjacent U hd]

end Net
end FourierEndpoint.WireNetwork
