import WireAmplify
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecificLimits.Normed

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u v w z

abbrev Tag (d : ℕ) := Fin (d-1) → ℕ

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {d : ℕ} {A : Type u} [Fintype A]

def entries (M : Matrix O I K) : ℕ := ∑ o, nnz (M o)

def piece (w : A → Tag d) (F : A → Matrix O I K) (t : Tag d) :=
  ∑ a, if w a = t then F a else 0

def Resolves (w : A → Tag d) (F : A → Matrix O I K) (h : Fin (d-1)) (c : ℕ) : Prop :=
  ∃ (J : Type v) (L : Type w) (R : Type z) (_ : Fintype J) (_ : Fintype L) (_ : Fintype R)
    (g : J → ℕ) (u : J → L → Tag d) (v : J → R → Tag d)
    (x : J → L → O → K) (y : J → R → I → K),
    (∑ j, g j) ≤ c ∧
    (∀ j l r, (u j l * v j r) h = g j) ∧
    ∀ t, piece w F t = ∑ j, ∑ l, ∑ r, if u j l * v j r = t then
      Matrix.vecMulVec (x j l) (y j r) else 0

def Cap (p : TensorPrice.{0,0} K ℝ d) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y K),
    p.value M ^ d ≤ (entries M : ℝ) * (M.rank : ℝ) ^ (d-1)

end FourierEndpoint.WireNetwork.Marked
