import WireRowBudget

open Finset

namespace FourierEndpoint.WireNetwork

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I]
    [Fintype V] [Fintype O]

namespace Net

variable (C : Net K I O V d)

theorem excess_light (hn : 3 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 3)
    (hw : C.wires univ < 4 * Fintype.card O) :
    Fintype.card I + C.lightOutputs.card ≤ (∑ v, C.forward.excess v) + 3 := by
  classical
  have h := C.count_light hn hf hs
  by_cases h0 : (C.forward.generators (Fintype.card I - 1)).Nonempty
  · have he := C.forward.first_generator h0
    omega
  rw [not_nonempty_iff_eq_empty.mp h0,card_empty] at h
  rw [C.wires_incoming] at hw
  obtain ⟨o,ho⟩ : ∃ o, C.incoming o < 4 := by
    by_contra! he
    have ha := sum_le_sum (s:=univ) (fun o _ => he o)
    rw [sum_const,card_univ,smul_eq_mul,mul_comm] at ha
    omega
  have hb := (hf o).trans (C.row_expansion o)
  omega

theorem distance_lower (hn : 3 ≤ Fintype.card I)
    (hf : ∀ o, Fintype.card I ≤ nnz (C.transfer univ o))
    (hs : RowDistance (C.transfer univ) 3) :
    min (4 * Fintype.card O)
      (Fintype.card I + 2*Fintype.card O + (C.transfer univ).rank - 3) ≤ C.wires univ := by
  by_cases hw : C.wires univ < 4 * Fintype.card O
  · have h := C.excess_light hn hf hs hw
    have hr := C.rank_active
    have he := C.payment hn hf
    rw [C.wires_incoming]
    omega
  exact (min_le_left ..).trans (le_of_not_gt hw)

end Net

theorem Unleveled.distance_lower (G : Unleveled K I O V) (h : G.DepthAtMost d)
    {M : Matrix O I K} (hm : G.Computes M)
    (hn : 3 ≤ Fintype.card I) (hf : ∀ o i, M o i ≠ 0) (hs : RowDistance M 3) :
    min (4 * Fintype.card O) (Fintype.card I + 2*Fintype.card O + M.rank - 3) ≤ G.wires := by
  have hrow (o : O) : Fintype.card I ≤ nnz (M o) := by simp [nnz,nz,hf]
  rw [← G.normalize_transfer h hm] at hs hrow ⊢
  exact ((G.normalize h).distance_lower hn hrow hs).trans (G.normalize_wires h)

end FourierEndpoint.WireNetwork
