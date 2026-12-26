import WireWalshGateMain
import WireFourierDistance

open Finset

namespace FourierEndpoint.WireNetwork

open RankOne Spectral OAI.LinearAlgebra.FiniteFourier

variable {K : Type} [Field K] [DecidableEq K] {d : ℕ}

theorem walsh_four_exact (h2 : (2 : K) ≠ 0) (hd : 2 ≤ d) :
    IsLeast (wireCosts (walshMatrix 2 K) d) 12 := by
  constructor
  · obtain ⟨C,hC,hm,h⟩ := walsh_four_upper h2 hd
    exact ⟨Unit,inferInstance,C,hC,hm,h⟩
  rintro _ ⟨V,_,C,hC,hm,rfl⟩
  have hc : Fintype.card (Cube 2) = 4 := by decide
  have hf : ∀ o i, walshMatrix 2 K o i ≠ 0 := by
    rw [walsh_eq_submatrix h2]
    exact fun _ _ => character_nonzero _ _
  have hs : RowDistance (walshMatrix 2 K) 2 := by
    rw [walsh_eq_submatrix h2]
    intro o p hop c
    exact character_distance (G:=Cube 2) (K:=K) (r:=2) (by omega)
      _ _ (fun h => hop ((walshEquiv h2 2).injective h)) c
  have hr : (walshMatrix 2 K).rank = Fintype.card (Cube 2) := by
    rw [walsh_eq_submatrix h2, Matrix.rank_submatrix]
    exact character_rank (walsh_admissible h2 2)
  have hh := C.triple_lower hC hm (show 3 ≤ Fintype.card (Cube 2) by omega) rfl hf hs hr
  rwa [hc] at hh

end FourierEndpoint.WireNetwork
