module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open SimpleGraph

namespace UniformForests

/-- The number of forests of `G` containing every edge of `X`. A forest is an acyclic subgraph
on all vertices of `G`; the empty forest counts. -/
noncomputable def numForests {V : Type*} (G : SimpleGraph V) (X : Set (Sym2 V)) : ℕ :=
  {F : SimpleGraph V | F ≤ G ∧ F.IsAcyclic ∧ X ⊆ F.edgeSet}.ncard

end UniformForests
