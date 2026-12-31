module

public import UniformForests.CardA2_MatrixTree
public import UniformForests.CardA3_DeterminantDeletion

@[expose] public section

open SimpleGraph Matrix

namespace UniformForests

private lemma le_deleteEdges_singleton_iff {V : Type*} (T G : SimpleGraph V) (e : Sym2 V) :
    T ≤ G.deleteEdges {e} ↔ T ≤ G ∧ e ∉ T.edgeSet := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, ← SimpleGraph.edgeSet_subset_edgeSet,
    SimpleGraph.edgeSet_deleteEdges, Set.subset_sdiff, Set.disjoint_singleton_right]

private lemma le_deleteEdges_pair_iff {V : Type*} (T G : SimpleGraph V) (e f : Sym2 V) :
    T ≤ G.deleteEdges {e, f} ↔ T ≤ G ∧ e ∉ T.edgeSet ∧ f ∉ T.edgeSet := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, ← SimpleGraph.edgeSet_subset_edgeSet,
    SimpleGraph.edgeSet_deleteEdges, Set.subset_sdiff, Set.disjoint_insert_right,
    Set.disjoint_singleton_right]

/-- For any finite simple graph `G` and any two distinct edges `e, f` of `G`,
    the events `{e ∈ T}` and `{f ∈ T}` are negatively correlated for a uniformly
    random spanning tree `T` of `G` (Feder–Mihail 1992 / Kirchhoff–Rayleigh). -/
theorem uniform_forests_negative_association.variants.spanning_tree (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard ≤
      {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ e ∈ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet}.ncard := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  by_cases hconn : G.Connected
  swap
  · have hempty : {T : SimpleGraph V | T ≤ G ∧ T.IsTree} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle htree
      exact hconn
        { preconnected := fun u v => SimpleGraph.Reachable.mono hle (htree.connected.preconnected u v)
          nonempty := htree.connected.nonempty }
    have hempty_ef : {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle htree _
      exact hconn
        { preconnected := fun u v => SimpleGraph.Reachable.mono hle (htree.connected.preconnected u v)
          nonempty := htree.connected.nonempty }
    simp [hempty, hempty_ef]
  let S : Set (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree}
  let Se : Set (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree ∧ e ∈ T.edgeSet}
  let Sf : Set (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet}
  let Sef : Set (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet}
  let Sc_e : Set (SimpleGraph V) := {T | T ≤ G.deleteEdges {e} ∧ T.IsTree}
  let Sc_f : Set (SimpleGraph V) := {T | T ≤ G.deleteEdges {f} ∧ T.IsTree}
  let Sc_ef : Set (SimpleGraph V) := {T | T ≤ G.deleteEdges {e, f} ∧ T.IsTree}
  have hSe_union : Se ∪ Sc_e = S := by
    ext T
    simp only [Se, Sc_e, S, Set.mem_union, Set.mem_ofPred_eq, le_deleteEdges_singleton_iff]
    tauto
  have hSe_disj : Disjoint Se Sc_e := by
    rw [Set.disjoint_left]
    intro T hT hTc
    simp only [Se, Sc_e, Set.mem_ofPred_eq, le_deleteEdges_singleton_iff] at hT hTc
    exact hTc.1.2 hT.2.2
  have hSf_union : Sf ∪ Sc_f = S := by
    ext T
    simp only [Sf, Sc_f, S, Set.mem_union, Set.mem_ofPred_eq, le_deleteEdges_singleton_iff]
    tauto
  have hSf_disj : Disjoint Sf Sc_f := by
    rw [Set.disjoint_left]
    intro T hT hTc
    simp only [Sf, Sc_f, Set.mem_ofPred_eq, le_deleteEdges_singleton_iff] at hT hTc
    exact hTc.1.2 hT.2.2
  have hSef_inter : Se ∩ Sf = Sef := by
    ext T
    simp only [Se, Sf, Sef, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    tauto
  have hSef_union : Se ∪ Sf ∪ Sc_ef = S := by
    ext T
    simp only [Se, Sf, Sc_ef, S, Set.mem_union, Set.mem_ofPred_eq, le_deleteEdges_pair_iff]
    tauto
  have hSef_disj : Disjoint (Se ∪ Sf) Sc_ef := by
    rw [Set.disjoint_left]
    intro T hT hTc
    simp only [Se, Sf, Sc_ef, Set.mem_union, Set.mem_ofPred_eq, le_deleteEdges_pair_iff] at hT hTc
    rcases hT with hT | hT
    · exact hTc.1.2.1 hT.2.2
    · exact hTc.1.2.2 hT.2.2
  have h_ne : S.ncard = Se.ncard + Sc_e.ncard := by
    rw [← hSe_union, Set.ncard_union_eq hSe_disj (Set.toFinite _) (Set.toFinite _)]
  have h_nf : S.ncard = Sf.ncard + Sc_f.ncard := by
    rw [← hSf_union, Set.ncard_union_eq hSf_disj (Set.toFinite _) (Set.toFinite _)]
  have h_nef : S.ncard + Sef.ncard = Se.ncard + Sf.ncard + Sc_ef.ncard := by
    have h1 : (Se ∪ Sf).ncard + Sc_ef.ncard = S.ncard := by
      rw [← hSef_union, Set.ncard_union_eq hSef_disj (Set.toFinite _) (Set.toFinite _)]
    have h2 : (Se ∪ Sf).ncard + Sef.ncard = Se.ncard + Sf.ncard := by
      rw [← hSef_inter, Set.ncard_union_add_ncard_inter Se Sf (Set.toFinite _) (Set.toFinite _)]
    omega
  let r : V := hconn.nonempty.some
  let L := reducedLapMatrix G r
  let u := reducedEdgeVec r e
  let v := reducedEdgeVec r f
  have hL : IsUnit L.det := det_reducedLapMatrix_ne_zero G hconn r
  have hSym : L.IsSymm := reducedLapMatrix_isSymm G r
  have hS : L.det = (S.ncard : ℝ) := matrix_tree G r
  have hSc_e : (reducedLapMatrix (G.deleteEdges {e}) r).det = (Sc_e.ncard : ℝ) :=
    matrix_tree (G.deleteEdges {e}) r
  have hSc_f : (reducedLapMatrix (G.deleteEdges {f}) r).det = (Sc_f.ncard : ℝ) :=
    matrix_tree (G.deleteEdges {f}) r
  have hSc_ef : (reducedLapMatrix (G.deleteEdges {e, f}) r).det = (Sc_ef.ncard : ℝ) :=
    matrix_tree (G.deleteEdges {e, f}) r
  have hdet_e : (Sc_e.ncard : ℝ) = L.det * (1 - dotProduct u (L⁻¹ *ᵥ u)) := by
    rw [← hSc_e, reducedLapMatrix_deleteEdges_singleton G r e he]
    exact det_sub_one_edge hL u
  have hdet_f : (Sc_f.ncard : ℝ) = L.det * (1 - dotProduct v (L⁻¹ *ᵥ v)) := by
    rw [← hSc_f, reducedLapMatrix_deleteEdges_singleton G r f hf]
    exact det_sub_one_edge hL v
  have hdet_ef : (Sc_ef.ncard : ℝ) =
      L.det * ((1 - dotProduct u (L⁻¹ *ᵥ u)) * (1 - dotProduct v (L⁻¹ *ᵥ v)) -
        (dotProduct u (L⁻¹ *ᵥ v)) ^ 2) := by
    rw [← hSc_ef, reducedLapMatrix_deleteEdges_pair G r e f he hf hef]
    exact det_sub_two_edges hL hSym u v
  have h_ne_R : (S.ncard : ℝ) = (Se.ncard : ℝ) + (Sc_e.ncard : ℝ) := by exact_mod_cast h_ne
  have h_nf_R : (S.ncard : ℝ) = (Sf.ncard : ℝ) + (Sc_f.ncard : ℝ) := by exact_mod_cast h_nf
  have h_nef_R : (S.ncard : ℝ) + (Sef.ncard : ℝ) =
      (Se.ncard : ℝ) + (Sf.ncard : ℝ) + (Sc_ef.ncard : ℝ) := by exact_mod_cast h_nef
  have hSe_eq : (Se.ncard : ℝ) = L.det * dotProduct u (L⁻¹ *ᵥ u) := by linarith
  have hSf_eq : (Sf.ncard : ℝ) = L.det * dotProduct v (L⁻¹ *ᵥ v) := by linarith
  have hSef_eq : (Sef.ncard : ℝ) =
      L.det * (dotProduct u (L⁻¹ *ᵥ u) * dotProduct v (L⁻¹ *ᵥ v) -
        (dotProduct u (L⁻¹ *ᵥ v)) ^ 2) := by linarith
  have hR : (Sef.ncard : ℝ) * (S.ncard : ℝ) ≤ (Se.ncard : ℝ) * (Sf.ncard : ℝ) := by
    rw [hSef_eq, ← hS, hSe_eq, hSf_eq]
    nlinarith [sq_nonneg (dotProduct u (L⁻¹ *ᵥ v)), sq_nonneg L.det]
  exact_mod_cast hR

end UniformForests
