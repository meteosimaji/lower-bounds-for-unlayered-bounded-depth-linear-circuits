import WireDegreeGramMain

open Finset

namespace FourierEndpoint.WireNetwork

open Spectral Marked

variable {K I O J L : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype J] [Fintype L]

theorem Marked.entries_transpose (Q : Matrix O I K) :
    entries Q.transpose = entries Q := by
  have ht {U V : Type} [Fintype U] [Fintype V] (M : Matrix U V K) :
      entries M = ∑ i, ∑ j, if M i j ≠ 0 then 1 else 0 := by
    simp only [entries,nnz,nz,card_filter]
  rw [ht,ht,sum_comm]
  rfl

theorem Spectral.three_volume (X : Matrix O I K) (B : Matrix I J K) (Y : Matrix J L K) :
    Phi K 3 (X * B * Y)^3 ≤ entries X * (entries B : ℝ) * entries Y := by
  classical
  let G := Dense.completeNet (d:=1) (by decide) X
  let F := Dense.completeNet (d:=1) (by decide) Y
  let C := G.sandwich F B
  have hs : C.sourceWires univ = entries Y := by
    simp only [C,Net.sourceWires,Net.bypass,nnz,nz,card_filter,
      Net.series,Net.seriesSource,Fintype.sum_sum_type,F,Dense.completeNet,Matrix.zero_apply,
      ne_eq, not_true_eq_false,Pi.one_apply,one_mul,↓reduceIte,sum_const_zero,zero_add,
      add_zero,entries]
    simp
  have h0 : C.skipCost univ 0 = 0 := by
    unfold C Net.sandwich
    rw [Net.skipCost, Net.series_skip_rank _ _ _ _ _ rfl, Nat.min_zero]
  have h1 : C.skipCost univ 1 = 0 := by
    unfold C
    rw [Net.skipCost,Net.sandwich_second_skip _ _ _ _ _ rfl,Matrix.rank_zero,Nat.min_zero]
  have hb : C.outWires univ 0 = entries B := G.sandwich_outWires F B 0 rfl
  have hx : C.outWires univ 1 ≤ entries X := by
    have h := G.sandwich_wires F B
    have hw {U V : Type} [Fintype U] [Fintype V] (T : Matrix U V K) :
        (Dense.completeNet (d:=1) (by decide) T).wires univ = entries T := by
      simp [Dense.completeNet,Net.wires,Net.inside,Net.bypass,entries]
    change C.wires univ ≤ _ at h
    unfold G F at h
    rw [hw,hw,← C.wire_budget,hs] at h
    change entries Y + (∑ j : Fin 2, C.outWires univ j) ≤ _ at h
    rw [Fin.sum_univ_two,hb] at h
    omega
  have h := C.sharp_volume (by decide) univ
  have ht : C.transfer univ = X*B*Y := by
    unfold C G F
    rw [Net.sandwich_transfer,Dense.complete_transfer,Dense.complete_transfer]
  rw [ht,hs] at h
  change Phi K 3 (X * B * Y)^3 ≤ (entries Y : ℝ) *
    ∏ j : Fin 2, ((C.outWires univ j : ℝ) + C.skipCost univ j) at h
  rw [Fin.prod_univ_two,h0,h1,hb,Nat.cast_zero,add_zero,add_zero] at h
  refine h.trans ?_
  calc
    _ ≤ (entries Y:ℝ) * (entries B * (entries X:ℝ)) := by gcongr
    _ = _ := by ring

end FourierEndpoint.WireNetwork
