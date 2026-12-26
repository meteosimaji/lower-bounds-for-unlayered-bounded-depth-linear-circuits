import WireSignalFrontier
import WireDistanceRate
import Mathlib.Data.Nat.Sqrt

namespace FourierEndpoint.WireNetwork.Net

open Finset

private theorem frontier_arithmetic {q n s a b g t l p h r : ℕ}
    (ha : 6*n ≤ s+5+a)
    (hg : n ≤ g+p)
    (hr : 2*n+p+t = r+l)
    (hw : 4*n+l+t ≤ s+5)
    (hh : q*n ≤ (q+1)*h+q*(p+t))
    (hb : (q+1)*h+g+q*a ≤ (q+1)*b)
    (he : s = r+b) :
    (13*q+7)*n ≤ (3*q+2)*s+10*q+5 := by
  have hq : 6*n+p+2*t+b ≤ 2*s+5 := by omega
  linarith only [Nat.mul_le_mul_left q ha, hg, Nat.mul_le_mul_left (q+1) hq,
    hh, hb, Nat.zero_le ((q+2)*t)]

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    [Fintype O] {d q : ℕ} (C : Net K I O V d)

theorem frontier_rate (hn : 5 ≤ Fintype.card I)
    (hq : (2*q+1)*(2*(q+1)) < Fintype.card I)
    (hc : Fintype.card I = Fintype.card O)
    (hf : ∀ o i, C.transfer univ o i ≠ 0)
    (hr : (C.transfer univ).rank = Fintype.card I)
    (hs : RowDistance (C.transfer univ) 5)
    (ht : RowDistance (C.transfer univ).transpose 5)
    (hu : RowUncertainty (C.transfer univ)) :
    (13*q+7) * Fintype.card I ≤ (3*q+2) * C.wires univ + 10*q+5 := by
  by_cases hw : C.wires univ < 5 * Fintype.card I
  · have hf' (o : O) : Fintype.card I ≤ nnz (C.transfer univ o) := by simp [nnz,nz,hf]
    have hb' (i : I) : Fintype.card O ≤ nnz (C.reversed.transfer univ i) := by
      simp [nnz,nz,C.reversed_transfer,hf]
    have hr' : (C.reversed.transfer univ).rank = Fintype.card I := by
      rw [C.reversed_transfer,Matrix.rank_transpose,hr]
    have ht' : RowDistance (C.reversed.transfer univ) 5 := by rwa [C.reversed_transfer]
    have ha := C.reversed.terminal_lower (by omega) hb' ht' hr'
      (by rwa [C.reversed_wires])
    rw [C.reversed_wires,C.terminal_reverse,← hc] at ha
    have hg := C.rank_supplied
    rw [hr] at hg
    have hrw := C.charge_sum (by omega) hf'
    rw [← hc] at hrw
    have hb := C.charge_bound (by omega) hf' hs (hr.trans hc) (by omega)
    rw [← hc] at hb
    have he := C.frontier_total hu hq
    rw [hr] at he
    exact frontier_arithmetic (by omega : 6*Fintype.card I ≤ C.wires univ+5+C.sourceToInternal)
      hg hrw (by omega) he (C.large_cost q) C.degree_split
  have h' := Nat.mul_le_mul_left (3*q+2) (le_of_not_gt hw)
  linarith only [h', Nat.zero_le q, Nat.zero_le (Fintype.card I), Nat.zero_le (q*Fintype.card I)]

theorem frontier_round {n s : ℕ} (hs : 25*n ≤ 6*s+30)
    (h : ∀ q : ℕ, 9 ≤ n → (2*q+1)*(2*(q+1)) < n → (13*q+7)*n ≤ (3*q+2)*s+10*q+5) :
    39*n ≤ 9*s+10*n.sqrt+75 := by
  have hlo := Nat.sqrt_le n
  have hhi := Nat.lt_succ_sqrt n
  by_cases hn : n.sqrt ≤ 7
  · nlinarith only [hs,hhi,Nat.mul_le_mul_right n.sqrt hn,hn]
  let q := (n.sqrt-2)/2
  have hq : 3 ≤ q := by unfold q; omega
  have h1 : 2*q+2 ≤ n.sqrt := by unfold q; omega
  have h2 : n.sqrt ≤ 2*q+3 := by unfold q; omega
  have h3 : (2*q+1)*(2*(q+1)) < n := by
    have hx := Nat.mul_le_mul h1 h1
    nlinarith only [hlo,hx,Nat.zero_le q]
  have h4 := h q (by nlinarith only [h3,hq,Nat.zero_le (q*q)]) h3
  have h5 : n ≤ (2*q+5)*n.sqrt := by
    nlinarith only [hhi,Nat.mul_le_mul_right n.sqrt h2]
  by_contra! he
  have h6 := Nat.mul_lt_mul_of_pos_left he (show 0 < 3*q+2 by omega)
  linarith only [h6,h4,h5,h2,hq]

end FourierEndpoint.WireNetwork.Net
