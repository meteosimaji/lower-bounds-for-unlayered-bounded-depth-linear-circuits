import WireColumnRatio
import WireSharpMain

namespace FourierEndpoint.WireNetwork.Spectral

open Marked

variable {K I O J : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O] [Fintype J]

theorem direct_rank_product (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hQ : ∀ j, nnz (Q.transpose j) ≠ 0 → p ≤ q * nnz (Q.transpose j)) :
    Phi K 2 (D + Q * A) ^ 2 ≤
      ((entries D : ℝ) / p + (entries A : ℝ) / q) *
      (q * (entries Q : ℝ) + p * ((Fintype.card O : ℝ) - Q.rank)) :=
  direct_product _ (canonical_cap (d := 2) K (by decide)) D Q A hp hq hQ

theorem direct_rank_ratio (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hQ : ∀ j, nnz (Q.transpose j) ≠ 0 → p ≤ q * nnz (Q.transpose j)) :
    2 * Phi K 2 (D + Q * A) ≤ (q : ℝ) / p * entries D + entries A + entries Q +
      (p : ℝ) / q * ((Fintype.card O : ℝ) - Q.rank) :=
  direct_ratio _ (canonical_cap (d := 2) K (by decide)) D Q A hp hq hQ

theorem direct_rank_lower (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K) :
    2 * Phi K 2 (D + Q * A) + ((Q * A).rank : ℝ) ≤
      (entries D : ℝ) + entries Q + entries A + Fintype.card O := by
  have h := direct_rank_ratio D Q A (p := 1) (q := 1) (by decide) (by decide)
    (fun _ hn => by omega)
  norm_num at h
  have hr : ((Q * A).rank : ℝ) ≤ Q.rank := Nat.cast_le.mpr (Matrix.rank_mul_le_left _ _)
  linarith

theorem direct_rank_scaled (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K)
    (hQ : ∀ j, 2 ≤ nnz (Q.transpose j)) :
    2 * Phi K 2 (D + Q * A) + 5 / 4 * ((Q * A).rank : ℝ) + (1 / 5) * (entries D : ℝ) ≤
      (entries D : ℝ) + entries Q + entries A + (5 / 4) * (Fintype.card O : ℝ) := by
  have h := direct_rank_ratio D Q A (p := 5) (q := 4) (by decide) (by decide)
    (fun j _ => by have := hQ j; omega)
  norm_num at h
  have hr : ((Q * A).rank : ℝ) ≤ Q.rank := Nat.cast_le.mpr (Matrix.rank_mul_le_left _ _)
  linarith

end FourierEndpoint.WireNetwork.Spectral
