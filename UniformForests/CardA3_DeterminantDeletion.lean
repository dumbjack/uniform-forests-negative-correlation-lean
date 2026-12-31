module

public import UniformForests.CardA1_Incidence

@[expose] public section

open SimpleGraph Matrix

namespace UniformForests

private lemma sum_neg_mul_mul_eq_neg_dotProduct {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (x y : m → ℝ) :
    ∑ k : m, (∑ j : m, -x j * A j k) * y k = -dotProduct x (A *ᵥ y) := by
  calc
    ∑ k : m, (∑ j : m, -x j * A j k) * y k
        = ∑ k : m, ∑ j : m, -(x j * (A j k * y k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ j : m, ∑ k : m, -(x j * (A j k * y k)) := Finset.sum_comm
    _ = -∑ j : m, ∑ k : m, x j * (A j k * y k) := by
          simp_rw [Finset.sum_neg_distrib]
    _ = -dotProduct x (A *ᵥ y) := by
          simp [dotProduct, mulVec, Finset.mul_sum]

private lemma dotProduct_mulVec_comm_of_isSymm {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hSym : A.IsSymm) (x y : m → ℝ) :
    dotProduct y (A *ᵥ x) = dotProduct x (A *ᵥ y) := by
  calc
    dotProduct y (A *ᵥ x)
        = ∑ j : m, ∑ k : m, y j * (A j k * x k) := by
          simp [dotProduct, mulVec, Finset.mul_sum]
    _ = ∑ k : m, ∑ j : m, y j * (A j k * x k) := Finset.sum_comm
    _ = ∑ k : m, ∑ j : m, x k * (A k j * y j) := by
          refine Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun j _ => ?_
          have hjk : A j k = A k j := by
            have := congr_fun (congr_fun hSym.eq k) j
            simpa [Matrix.transpose_apply] using this
          rw [hjk]
          ring
    _ = dotProduct x (A *ᵥ y) := by
          simp [dotProduct, mulVec, Finset.mul_sum]

theorem det_sub_one_edge {m : Type*} [Fintype m] [DecidableEq m]
    {L : Matrix m m ℝ} (hL : IsUnit L.det) (u : m → ℝ) :
    (L - Matrix.vecMulVec u u).det = L.det * (1 - dotProduct u (L⁻¹ *ᵥ u)) := by
  let U : Matrix m (Fin 1) ℝ := fun i _ => u i
  let V : Matrix (Fin 1) m ℝ := fun _ j => -u j
  have hsub : L - Matrix.vecMulVec u u = L + U * V := by
    ext i j
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
    simp [U, V]
    ring
  rw [hsub, Matrix.det_add_mul U V hL]
  congr 1
  rw [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq]
  have h00 : (V * L⁻¹ * U) 0 0 = -dotProduct u (L⁻¹ *ᵥ u) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simpa [U, V] using sum_neg_mul_mul_eq_neg_dotProduct L⁻¹ u u
  rw [h00]
  ring

theorem det_sub_two_edges {m : Type*} [Fintype m] [DecidableEq m]
    {L : Matrix m m ℝ} (hL : IsUnit L.det) (hSym : L.IsSymm) (u v : m → ℝ) :
    (L - Matrix.vecMulVec u u - Matrix.vecMulVec v v).det =
      L.det * ((1 - dotProduct u (L⁻¹ *ᵥ u)) * (1 - dotProduct v (L⁻¹ *ᵥ v)) -
        (dotProduct u (L⁻¹ *ᵥ v)) ^ 2) := by
  let U : Matrix m (Fin 2) ℝ := fun i j => if j = 0 then u i else v i
  let V : Matrix (Fin 2) m ℝ := fun j i => -(U i j)
  have hsub : L - Matrix.vecMulVec u u - Matrix.vecMulVec v v = L + U * V := by
    ext i j
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
    simp [U, V]
    ring
  rw [hsub, Matrix.det_add_mul U V hL]
  congr 1
  rw [Matrix.det_fin_two]
  have h00 : (V * L⁻¹ * U) 0 0 = -dotProduct u (L⁻¹ *ᵥ u) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simpa [U, V] using sum_neg_mul_mul_eq_neg_dotProduct L⁻¹ u u
  have h11 : (V * L⁻¹ * U) 1 1 = -dotProduct v (L⁻¹ *ᵥ v) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simpa [U, V] using sum_neg_mul_mul_eq_neg_dotProduct L⁻¹ v v
  have h01 : (V * L⁻¹ * U) 0 1 = -dotProduct u (L⁻¹ *ᵥ v) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simpa [U, V] using sum_neg_mul_mul_eq_neg_dotProduct L⁻¹ u v
  have h10 : (V * L⁻¹ * U) 1 0 = -dotProduct v (L⁻¹ *ᵥ u) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simpa [U, V] using sum_neg_mul_mul_eq_neg_dotProduct L⁻¹ v u
  have hvu : dotProduct v (L⁻¹ *ᵥ u) = dotProduct u (L⁻¹ *ᵥ v) :=
    dotProduct_mulVec_comm_of_isSymm hSym.inv u v
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    h00, h11, h01, h10, hvu]
  ring

theorem reducedLapMatrix_deleteEdges_singleton {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) [DecidableRel (G.deleteEdges {e}).Adj] :
    reducedLapMatrix (G.deleteEdges {e}) r =
      reducedLapMatrix G r - Matrix.vecMulVec (reducedEdgeVec r e) (reducedEdgeVec r e) := by
  classical
  rw [reducedLapMatrix_eq_mul_transpose, reducedLapMatrix_eq_mul_transpose]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, reducedIncMatrix, orientedIncMatrix, reducedEdgeVec]
  have hsum :
      (∑ x : Sym2 V,
        (if x ∈ G.edgeSet then orientedEdgeVec x i.1 else 0) *
          (if x ∈ G.edgeSet then orientedEdgeVec x j.1 else 0)) -
      (∑ x : Sym2 V,
        (if x ∈ (G.deleteEdges {e}).edgeSet then orientedEdgeVec x i.1 else 0) *
          (if x ∈ (G.deleteEdges {e}).edgeSet then orientedEdgeVec x j.1 else 0)) =
      orientedEdgeVec e i.1 * orientedEdgeVec e j.1 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ x : Sym2 V,
            (if x = e then orientedEdgeVec e i.1 * orientedEdgeVec e j.1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxe : x = e
            · subst hxe; simp [he]
            · simp [hxe, SimpleGraph.edgeSet_deleteEdges]
      _ = orientedEdgeVec e i.1 * orientedEdgeVec e j.1 := by simp
  linarith

theorem reducedLapMatrix_deleteEdges_pair {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (e f : Sym2 V)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f)
    [DecidableRel (G.deleteEdges {e, f}).Adj] :
    reducedLapMatrix (G.deleteEdges {e, f}) r =
      reducedLapMatrix G r -
        Matrix.vecMulVec (reducedEdgeVec r e) (reducedEdgeVec r e) -
        Matrix.vecMulVec (reducedEdgeVec r f) (reducedEdgeVec r f) := by
  classical
  rw [reducedLapMatrix_eq_mul_transpose, reducedLapMatrix_eq_mul_transpose]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, reducedIncMatrix, orientedIncMatrix, reducedEdgeVec]
  have hsum :
      (∑ x : Sym2 V,
        (if x ∈ G.edgeSet then orientedEdgeVec x i.1 else 0) *
          (if x ∈ G.edgeSet then orientedEdgeVec x j.1 else 0)) -
      (∑ x : Sym2 V,
        (if x ∈ (G.deleteEdges {e, f}).edgeSet then orientedEdgeVec x i.1 else 0) *
          (if x ∈ (G.deleteEdges {e, f}).edgeSet then orientedEdgeVec x j.1 else 0)) =
      orientedEdgeVec e i.1 * orientedEdgeVec e j.1 +
        orientedEdgeVec f i.1 * orientedEdgeVec f j.1 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ x : Sym2 V,
            ((if x = e then orientedEdgeVec e i.1 * orientedEdgeVec e j.1 else 0) +
              (if x = f then orientedEdgeVec f i.1 * orientedEdgeVec f j.1 else 0)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxe : x = e
            · subst hxe; simp [he, hef]
            · by_cases hxf : x = f
              · subst hxf; simp [hf, hef.symm]
              · simp [hxe, hxf, SimpleGraph.edgeSet_deleteEdges]
      _ = orientedEdgeVec e i.1 * orientedEdgeVec e j.1 +
            orientedEdgeVec f i.1 * orientedEdgeVec f j.1 := by
            rw [Finset.sum_add_distrib]
            simp
  linarith

end UniformForests
