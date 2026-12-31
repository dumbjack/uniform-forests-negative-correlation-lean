module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Set.Card

@[expose] public section

open SimpleGraph Matrix

namespace UniformForests

/-- Reduced Laplacian matrix of `G` obtained by deleting row and column `r`. -/
noncomputable def reducedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℝ :=
  (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val

/-- Oriented edge vector for `e = s(u, v)` using a linear order on `V`:
    `+1` at `min u v`, `-1` at `max u v` when `u ≠ v`, and `0` for loops. -/
def orientedEdgeVec {V : Type*} [LinearOrder V] (e : Sym2 V) : V → ℝ :=
  Sym2.lift ⟨fun u v x =>
    if u = v then 0
    else if x = min u v then 1
    else if x = max u v then -1
    else 0, by
    intro u v
    funext x
    by_cases h : u = v
    · simp [h]
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', min_comm, max_comm]⟩ e

/-- Oriented incidence matrix `B_G : Matrix V (Sym2 V) ℝ` (zero on non-edges). -/
noncomputable def orientedIncMatrix {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V (Sym2 V) ℝ :=
  fun v e => by
    classical
    exact if e ∈ G.edgeSet then orientedEdgeVec e v else 0

/-- Reduced oriented edge vector restricted to `{v : V // v ≠ r}`. -/
def reducedEdgeVec {V : Type*} [LinearOrder V] (r : V) (e : Sym2 V) :
    {v : V // v ≠ r} → ℝ :=
  fun v => orientedEdgeVec e v.1

/-- Reduced oriented incidence matrix restricted to rows `{v : V // v ≠ r}`. -/
noncomputable def reducedIncMatrix {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Matrix {v : V // v ≠ r} (Sym2 V) ℝ :=
  fun v e => orientedIncMatrix G v.1 e

end UniformForests
