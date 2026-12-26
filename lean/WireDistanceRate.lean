import WireLargeCost

open Finset

namespace FourierEndpoint.WireNetwork.Net

private theorem rate_arithmetic {m n s a b g t l p h r : ℕ}
    (hm : 1 ≤ m)
    (ha : 6*n ≤ s+5+a)
    (hg : n ≤ g+p)
    (hr : 2*n+p+t = r+l)
    (hw : 4*n+l+t ≤ s+5)
    (hh : n ≤ 2*h+p+t)
    (hb : (m+1)*h+g+m*a ≤ (m+1)*b)
    (he : s = r+b) :
    (25*m+15)*n ≤ (6*m+4)*s+20*m+10 := by
  have hq : 6*n+p+2*t+b ≤ 2*s+5 := by omega
  linarith only [Nat.mul_le_mul_left m ha, hg, Nat.mul_le_mul_left (m+1) hq,
    Nat.mul_le_mul_left (m+1) hh, hb, Nat.mul_le_mul_right p hm, Nat.zero_le ((m+1)*t)]

private theorem rate_round {m n s : ℕ}
    (hn : 13 ≤ n) (he : n ≤ 4*(m+2))
    (hs : (25*m+15)*n ≤ (6*m+4)*s+20*m+10) :
    25*n ≤ 6*s+28 := by
  by_contra! h
  have ha : 6*s+29 ≤ 25*n := by omega
  linarith only [Nat.mul_le_mul_left (6*m+4) ha,hn,he,hs,show 2 ≤ m by omega]


variable {K I O V : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    [Fintype V] {d m : ℕ} (C : Net K I O V d)

theorem distance_rate (hm : 1 ≤ m) (hl : 2*(m+2) ≤ Fintype.card I)
    (hn : Fintype.card I = Fintype.card O)
    (hf : ∀ o i, C.transfer univ o i ≠ 0)
    (hr : (C.transfer univ).rank = Fintype.card I)
    (hs : RowDistance (C.transfer univ) (2*m+3))
    (ht : RowDistance (C.transfer univ).transpose 5) :
    (25*m+15) * Fintype.card I ≤ (6*m+4) * C.wires univ + 20*m+10 := by
  by_cases hw : C.wires univ < 5 * Fintype.card I
  · have hf' (o : O) : Fintype.card I ≤ nnz (C.transfer univ o) := by simp [nnz,nz,hf]
    have hb' (i : I) : Fintype.card O ≤ nnz (C.reversed.transfer univ i) := by
      simp [nnz,nz,C.reversed_transfer,hf]
    have hs' : RowDistance (C.transfer univ) 5 :=
      fun o p h c => le_trans (by omega : 5 ≤ 2*m+3) (hs o p h c)
    have hr' : (C.reversed.transfer univ).rank = Fintype.card I := by
      rw [C.reversed_transfer,Matrix.rank_transpose,hr]
    have ht' : RowDistance (C.reversed.transfer univ) 5 := by rwa [C.reversed_transfer]
    have ha := C.reversed.terminal_lower (by omega) hb' ht' hr'
      (by rwa [C.reversed_wires])
    rw [C.reversed_wires,C.terminal_reverse,← hn] at ha
    have hg := C.rank_supplied
    rw [hr] at hg
    have hq := C.charge_sum (by omega) hf'
    rw [← hn] at hq
    have hb := C.charge_bound (by omega) hf' hs' (hr.trans hn) (by omega)
    rw [← hn] at hb
    have he := C.large_lower hl hf' (by omega) hs
    rw [hr] at he
    exact rate_arithmetic hm (by omega : 6*Fintype.card I ≤ C.wires univ+5+C.sourceToInternal)
      hg hq (by omega) he (C.large_cost m) C.degree_split
  have h' := Nat.mul_le_mul_left (6*m+4) (le_of_not_gt hw)
  linarith only [h', Nat.zero_le m, Nat.zero_le (Fintype.card I), Nat.zero_le (m*Fintype.card I)]

theorem distance_rate_half (hn : 13 ≤ Fintype.card I)
    (hc : Fintype.card I = Fintype.card O)
    (hf : ∀ o i, C.transfer univ o i ≠ 0)
    (hr : (C.transfer univ).rank = Fintype.card I)
    (hs : RowDistance (C.transfer univ) ((Fintype.card I + 1)/2))
    (ht : RowDistance (C.transfer univ).transpose 5) :
    25 * Fintype.card I ≤ 6 * C.wires univ + 28 := by
  let m := (Fintype.card I - 5)/4
  have hm : 1 ≤ m := by unfold m; omega
  have he : 2*(m+2) ≤ Fintype.card I := by unfold m; omega
  have h : 2*m+3 ≤ (Fintype.card I+1)/2 := by unfold m; omega
  have hs' : RowDistance (C.transfer univ) (2*m+3) :=
    fun o p n c => h.trans (hs o p n c)
  exact rate_round hn (by unfold m; omega) (C.distance_rate hm he hc hf hr hs' ht)

end FourierEndpoint.WireNetwork.Net
