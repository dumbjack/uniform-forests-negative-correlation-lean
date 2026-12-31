module

public import UniformForests.Defs

@[expose] public section

open SimpleGraph Matrix Finset

namespace UniformForests

private lemma orientedEdgeVec_apply_of_not_mem {V : Type*} [LinearOrder V]
    {e : Sym2 V} {x : V} (hx : x ∉ e) : orientedEdgeVec e x = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [orientedEdgeVec, Sym2.lift_mk]
    by_cases h : u = v
    · simp [h]
    · simp only [h, ↓reduceIte]
      simp only [Sym2.mem_iff, not_or] at hx
      have hmin : x ≠ min u v := by
        rcases min_choice u v with hm | hm <;> simp [hm, hx.1, hx.2]
      have hmax : x ≠ max u v := by
        rcases max_choice u v with hm | hm <;> simp [hm, hx.1, hx.2]
      simp [hmin, hmax]

private lemma orientedEdgeVec_sq_of_mem_of_not_isDiag {V : Type*} [LinearOrder V]
    {e : Sym2 V} {x : V} (hd : ¬ e.IsDiag) (hx : x ∈ e) :
    orientedEdgeVec e x * orientedEdgeVec e x = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := by simpa using hd
    simp only [orientedEdgeVec, Sym2.lift_mk, hne, ↓reduceIte]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [min_eq_left hlt.le, max_eq_right hlt.le]
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [hne.symm]
    · simp only [min_eq_right hgt.le, max_eq_left hgt.le]
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [hne]

private lemma orientedEdgeVec_mul_of_ne {V : Type*} [LinearOrder V]
    {i j : V} (hne : i ≠ j) :
    orientedEdgeVec s(i, j) i * orientedEdgeVec s(i, j) j = -1 := by
  simp only [orientedEdgeVec, Sym2.lift_mk, hne, ↓reduceIte]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [min_eq_left hlt.le, max_eq_right hlt.le, hne.symm]
  · simp [min_eq_right hgt.le, max_eq_left hgt.le, hne]

private lemma sym2_eq_mk_of_mem_of_mem {V : Type*} {e : Sym2 V} {i j : V}
    (hij : i ≠ j) (hi : i ∈ e) (hj : j ∈ e) : e = s(i, j) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hij

theorem orientedIncMatrix_mul_transpose_eq_lapMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    orientedIncMatrix G * (orientedIncMatrix G)ᵀ = G.lapMatrix ℝ := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    calc
      ∑ e : Sym2 V, orientedIncMatrix G i e * orientedIncMatrix G i e
          = ∑ e : Sym2 V, if e ∈ G.incidenceSet i then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : e ∈ G.edgeSet
            · by_cases hi : i ∈ e
              · have hinc : e ∈ G.incidenceSet i := ⟨he, hi⟩
                simp only [orientedIncMatrix, he, hinc, ↓reduceIte]
                exact orientedEdgeVec_sq_of_mem_of_not_isDiag
                  (G.not_isDiag_of_mem_edgeSet he) hi
              · have hinc : e ∉ G.incidenceSet i := fun h => hi h.2
                simp only [orientedIncMatrix, he, hinc, ↓reduceIte,
                  orientedEdgeVec_apply_of_not_mem hi, mul_zero]
            · have hinc : e ∉ G.incidenceSet i := fun h => he h.1
              simp only [orientedIncMatrix, he, hinc, ↓reduceIte, mul_zero]
      _ = ((G.incidenceFinset i).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2
            ext e
            simp [SimpleGraph.mem_incidenceFinset]
      _ = (G.degree i : ℝ) := by
            rw [G.card_incidenceFinset_eq_degree]
      _ = G.lapMatrix ℝ i i := by
            simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · rw [Finset.sum_eq_single s(i, j)]
    · by_cases he : s(i, j) ∈ G.edgeSet
      · have hadj : G.Adj i j := by simpa [SimpleGraph.mem_edgeSet] using he
        simp only [orientedIncMatrix, he, ↓reduceIte, orientedEdgeVec_mul_of_ne hij]
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij, hadj]
      · have hnadj : ¬ G.Adj i j := by simpa [SimpleGraph.mem_edgeSet] using he
        simp only [orientedIncMatrix, he, ↓reduceIte, mul_zero]
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij, hnadj]
    · intro e _ hne
      by_cases he : e ∈ G.edgeSet
      · simp only [orientedIncMatrix, he, ↓reduceIte]
        by_cases hi : i ∈ e
        · have hj : j ∉ e := fun hj => hne (sym2_eq_mk_of_mem_of_mem hij hi hj)
          simp [orientedEdgeVec_apply_of_not_mem hj]
        · simp [orientedEdgeVec_apply_of_not_mem hi]
      · simp [orientedIncMatrix, he]
    · intro h
      exact absurd (Finset.mem_univ s(i, j)) h

theorem reducedLapMatrix_eq_mul_transpose {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    reducedLapMatrix G r = reducedIncMatrix G r * (reducedIncMatrix G r)ᵀ := by
  ext i j
  rw [reducedLapMatrix, Matrix.submatrix_apply, ← orientedIncMatrix_mul_transpose_eq_lapMatrix G]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, reducedIncMatrix]

theorem reducedLapMatrix_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (reducedLapMatrix G r).IsSymm := by
  ext i j
  simpa [reducedLapMatrix, Matrix.transpose_apply, Matrix.submatrix_apply] using
    (G.isSymm_lapMatrix ℝ).apply i.1 j.1

theorem det_reducedLapMatrix_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (r : V) :
    IsUnit ((reducedLapMatrix G r).det) := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ x : {v : V // v ≠ r} → ℝ, reducedLapMatrix G r *ᵥ x = 0 → x = 0 := by
    intro x hx
    let x' : V → ℝ := fun v => if h : v ≠ r then x ⟨v, h⟩ else 0
    have hx'_r : x' r = 0 := by simp [x']
    have hquad : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x' x' = 0 := by
      rw [Matrix.toLinearMap₂'_apply']
      have hdot : x' ⬝ᵥ (G.lapMatrix ℝ *ᵥ x') = x ⬝ᵥ (reducedLapMatrix G r *ᵥ x) := by
        simp only [dotProduct, mulVec, reducedLapMatrix, submatrix_apply]
        have hsum_inner : ∀ i : V,
            (∑ j : V, G.lapMatrix ℝ i j * x' j) =
            ∑ j : {v : V // v ≠ r}, G.lapMatrix ℝ i j.1 * x j := by
          intro i
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter (· ≠ r)) (s₂ := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          · exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun j hj => by simp [x', (Finset.mem_filter.mp hj).2])
          · intro j _ hj
            have : j = r := by simpa using hj
            simp [this, hx'_r]
        simp_rw [hsum_inner]
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (· ≠ r)) (s₂ := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        · exact Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
            (fun i hi => by simp [x', (Finset.mem_filter.mp hi).2])
        · intro i _ hi
          have : i = r := by simpa using hi
          simp [this, hx'_r]
      rw [hdot, hx, dotProduct_zero]
    have hconst : ∀ i j : V, G.Reachable i j → x' i = x' j :=
      (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x').mp hquad
    ext ⟨v, hv⟩
    have := hconst v r (hconn v r)
    simpa [x', hv, hx'_r] using this
  intro x y hxy
  have h0 : reducedLapMatrix G r *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) h0)

end UniformForests
