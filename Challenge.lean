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

/-- The conjecture holds for the complete graph $K_n$ for all large $n$ [St11]. -/
theorem uniform_forests_negative_association.variants.complete :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ e f : Sym2 (Fin n), e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet →
      f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet → e ≠ f →
      numForests (⊤ : SimpleGraph (Fin n)) {e, f} * numForests (⊤ : SimpleGraph (Fin n)) ∅ ≤
        numForests (⊤ : SimpleGraph (Fin n)) {e} * numForests (⊤ : SimpleGraph (Fin n)) {f} := by
  sorry

/-- The inequality holds with a factor `2` on the right-hand side [BH20, Propositions 4.21 and
4.25]. -/
theorem uniform_forests_negative_association.variants.factor_two (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    numForests G {e, f} * numForests G ∅ ≤ 2 * (numForests G {e} * numForests G {f}) := by
  sorry

/-- For any finite simple graph `G` and any two distinct edges `e, f` of `G`,
    the events `{e ∈ T}` and `{f ∈ T}` are negatively correlated for a uniformly
    random spanning tree `T` of `G` (Feder–Mihail 1992 / Kirchhoff–Rayleigh). -/
theorem uniform_forests_negative_association.variants.spanning_tree (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard ≤
      {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ e ∈ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet}.ncard := by
  sorry

end UniformForests
