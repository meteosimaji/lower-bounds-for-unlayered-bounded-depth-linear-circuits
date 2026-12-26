import WireFirstResult
import WirePadTransfer
import WirePadCount
import WireFirstCutCount
import WireRestrictActive

/-! Complete first-missing-level estimate: pad each compressed class, bound
its wire product by the marked cut and original wire count, then interpolate.
No local volume certificate remains a hypothesis. -/
namespace FourierEndpoint.WireNetwork
open Finset
namespace Net
universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}
    [Field K] [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]
    (G : Net K I O V d) (U : Finset V)

theorem firstCut_volume [DecidableEq I] [DecidableEq O] [Fintype V] (hd : 3 ≤ d) (j : ℕ) (hj : j ∈ range (d-1)) :
    let H := (G.requireThrough j).compress (j+1) (by omega) (by have h := mem_range.mp hj; omega)
    let T := U.subtype (fun v => (G.requireThrough j).forward.level v ≠ j+1)
    (H.pad T).volume univ ≤ G.wires U ^ (d-2) * G.kAt U j := by
  classical
  have hJ := mem_range.mp hj
  have hj' : j+1 < d := by omega
  let H := (G.requireThrough j).compress (j+1) (by omega) hj'
  let T := U.subtype (fun v => (G.requireThrough j).forward.level v ≠ j+1)
  change (H.pad T).volume univ ≤ _
  have hW : H.wires T ≤ G.wires U := G.compressed_first_wires_le j hj' U
  have hK : H.cutCount T j ≤ G.kAt U j := G.compressed_first_cutCount_le j hj' U
  unfold volume
  rw [← Finset.prod_erase_mul _ _ hj]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _i ∈ (range (d-1)).erase j, G.wires U := by
        apply Finset.prod_le_prod
        intro i hi
        exact (H.pad_layer_le_cutCount T i (by omega)).trans ((H.cutCount_le_wires T i).trans hW)
      _ = _ := by rw [prod_const,card_erase_of_mem hj,card_range,show d-1-1 = d-2 by omega]
  · exact (H.pad_layer_le_cutCount T j (by omega)).trans hK

theorem firstCut_price [Fintype V] (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    (j : ℕ) (hj : j ∈ range (d-1)) :
    p.value (G.firstMissingTransfer U j)^d ≤
      (Fintype.card O : ℝ)*(G.wires U : ℝ)^(d-2)*(G.kAt U j : ℝ) := by
  classical
  have hJ := mem_range.mp hj
  have hj' : j+1 < d := by omega
  let H := (G.requireThrough j).compress (j+1) (by omega) hj'
  let T := U.subtype (fun v => (G.requireThrough j).forward.level v ≠ j+1)
  have hv : (H.pad T).volume univ ≤ G.wires U ^ (d-2) * G.kAt U j :=
    G.firstCut_volume U hd j hj
  have ht : (H.pad T).transfer univ = G.firstMissingTransfer U j := by
    rw [H.pad_transfer T (by omega : 2 ≤ d-1)]
    calc
      H.transfer T = (G.requireThrough j).transfer
          (U.filter fun v => (G.requireThrough j).forward.level v ≠ j+1) :=
        (G.requireThrough j).compress_transfer (j+1) (by omega) hj' U
      _ = G.firstMissingTransfer U j := by simp only [requireThrough_level, firstMissingTransfer]
  have hp := (H.pad T).price_volume q (H.pad_layered T) univ
  rw [ht] at hp
  calc
    _ ≤ ((G.firstMissingTransfer U j).rank : ℝ) * q.value (G.firstMissingTransfer U j) ^ (d-1) := interpolate _
    _ ≤ (Fintype.card O : ℝ) * ((H.pad T).volume univ : ℝ) := by
      apply mul_le_mul (Nat.cast_le.mpr (Matrix.rank_le_card_height _)) hp
      · exact pow_nonneg (q.unit.pos _) _
      · positivity
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact_mod_cast hv

/-- The sharp first-missing-level bound for every weighted network,
including infinite ambient vertex types with finite active support. -/
theorem price_first_complete (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ)*p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      (((d-1 : ℕ) : ℝ)^2) *
      ((Fintype.card O : ℝ)*(G.wires U : ℝ)^(d-2)) ^ (1/((d-1 : ℕ) : ℝ)) := by
  classical
  let H := G.restrictActive U
  have hh := H.price_first_general univ (by omega : 2 ≤ d) p
    (fun j hj => H.firstCut_price univ hd p q interpolate j hj)
  rw [G.restrictActive_transfer U,G.restrictActive_wires U] at hh
  exact hh

end Net
end FourierEndpoint.WireNetwork

#print axioms FourierEndpoint.WireNetwork.Net.firstCut_volume
#print axioms FourierEndpoint.WireNetwork.Net.firstCut_price
#print axioms FourierEndpoint.WireNetwork.Net.price_first_complete
