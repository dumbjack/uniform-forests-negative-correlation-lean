module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
public import Solution.Defs

@[expose] public section

open SimpleGraph

namespace UniformForests
section FactorTwoProof

private lemma ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private lemma ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private lemma dite_pos {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by simp [h]

private lemma dite_neg {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by simp [h]

/-! ### Part 1: Quadratic Forms with At Most One Positive Eigenvalue -/

/-- A real symmetric matrix `A` has at most one positive eigenvalue (expressed via the existence
of a hyperplane on which its quadratic form is negative semidefinite). -/
private def AtMostOnePosEig {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ ℓ : ι → ℝ, ∀ x : ι → ℝ, (∑ i, ℓ i * x i) = 0 →
    (∑ i, ∑ j, x i * A i j * x j) ≤ 0

/-- Quadratic form associated with a real matrix `A`. -/
private def quadForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- Bilinear form associated with a real matrix `A`. -/
private def bilinForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private lemma quadForm_sub_smul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hSymm : ∀ i j, A i j = A j i) (x u : ι → ℝ) (t : ℝ) :
    quadForm A (fun i => x i - t * u i) =
      quadForm A x - 2 * t * bilinForm A u x + t ^ 2 * quadForm A u := by
  unfold quadForm bilinForm
  have h1 : ∀ i j, (x i - t * u i) * A i j * (x j - t * u j) =
      x i * A i j * x j - t * (u i * A i j * x j) - t * (x i * A i j * u j) +
        t ^ 2 * (u i * A i j * u j) := by
    intro i j; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsym : (∑ i, ∑ j, x i * A i j * u j) = ∑ i, ∑ j, u i * A i j * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSymm j i]; ring
  rw [hsym]; ring

/-- Reversed Cauchy–Schwarz inequality for a symmetric matrix with at most one positive
eigenvalue: if `uᵀ A u > 0`, then `(uᵀ A x)² ≥ (uᵀ A u)(xᵀ A x)` for all `x`. -/
private lemma rev_cauchy_schwarz {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hSymm : ∀ i j, A i j = A j i) (hEig : AtMostOnePosEig A)
    {u : ι → ℝ} (hu : 0 < quadForm A u) (x : ι → ℝ) :
    quadForm A u * quadForm A x ≤ (bilinForm A u x) ^ 2 := by
  obtain ⟨ℓ, hℓ⟩ := hEig
  have hℓu : (∑ i, ℓ i * u i) ≠ 0 := by
    intro h0
    have := hℓ u h0
    exact not_le_of_gt hu this
  set t : ℝ := (∑ i, ℓ i * x i) / (∑ i, ℓ i * u i)
  have hy0 : (∑ i, ℓ i * (x i - t * u i)) = 0 := by
    have hmul : ∀ i, ℓ i * (x i - t * u i) = ℓ i * x i - t * (ℓ i * u i) := by intro i; ring
    simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [t]
    field_simp [hℓu]
    ring
  have hle : quadForm A (fun i => x i - t * u i) ≤ 0 := hℓ _ hy0
  rw [quadForm_sub_smul hSymm x u t] at hle
  have hsq : 0 ≤ (t * quadForm A u - bilinForm A u x) ^ 2 := sq_nonneg _
  nlinarith

/-- If a real symmetric matrix `B` on a finite type `α` has nonnegative entries, a strictly
positive eigenvector `w` with eigenvalue `1`, star-connectedness at `i₀`, and satisfies
`yᵀ B y ≤ ‖B y‖²` for all `y`, then `yᵀ B y ≤ 0` whenever `w · y = 0`. -/
private lemma normalized_step {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (hSymm : B.IsSymm) (hNonneg : ∀ i j, 0 ≤ B i j)
    (w : α → ℝ) (hwPos : ∀ i, 0 < w i) (hBw : B.mulVec w = w)
    (i₀ : α) (hStar : ∀ i, i ≠ i₀ → 0 < B i₀ i)
    (hGap : ∀ y : α → ℝ, (∑ i, ∑ j, y i * B i j * y j) ≤ ∑ i, (B.mulVec y i) ^ 2) :
    ∀ y : α → ℝ, (∑ i, w i * y i) = 0 → (∑ i, ∑ j, y i * B i j * y j) ≤ 0 := by
  have hHerm : B.IsHermitian := hSymm
  let b := hHerm.eigenvectorBasis
  let ev := hHerm.eigenvalues
  -- Step 1: Every eigenvalue μ satisfies |μ| ≤ 1 (elementary max-ratio bound).
  have hev_le_one : ∀ k : α, ev k ≤ 1 := by
    intro k
    let v : α → ℝ := (b k).ofLp
    have hv_ne : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : b k = 0 := by
        ext i; exact h i
      have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hnonempty : (Finset.univ : Finset α).Nonempty := by
      obtain ⟨i, _⟩ := hv_ne; exact ⟨i, Finset.mem_univ i⟩
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i| / w i) hnonempty
    have hcm_pos : 0 < |v m| / w m := by
      obtain ⟨i, hi⟩ := hv_ne
      have : 0 < |v i| / w i := div_pos (abs_pos.mpr hi) (hwPos i)
      exact lt_of_lt_of_le this (hm_max i (Finset.mem_univ i))
    have hvm_pos : 0 < |v m| := by
      have := mul_pos hcm_pos (hwPos m)
      rwa [div_mul_cancel₀ _ (ne_of_gt (hwPos m))] at this
    have hBv : B.mulVec v = ev k • v := hHerm.mulVec_eigenvectorBasis k
    have h1 : |ev k| * |v m| = |B.mulVec v m| := by
      rw [hBv, Pi.smul_apply, smul_eq_mul, abs_mul]
    have h2 : |B.mulVec v m| ≤ (|v m| / w m) * w m := by
      have hBm : B.mulVec v m = ∑ j, B m j * v j := rfl
      rw [hBm]
      calc |∑ j, B m j * v j|
          ≤ ∑ j, |B m j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, B m j * |v j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hNonneg m j)]
        _ ≤ ∑ j, B m j * ((|v m| / w m) * w j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj := hm_max j (Finset.mem_univ j)
            have hj' : |v j| ≤ (|v m| / w m) * w j := (div_le_iff₀ (hwPos j)).mp hj
            exact mul_le_mul_of_nonneg_left hj' (hNonneg m j)
        _ = (|v m| / w m) * ∑ j, B m j * w j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (|v m| / w m) * w m := by
            have := congr_fun hBw m
            exact congrArg ((|v m| / w m) * ·) this
    rw [div_mul_cancel₀ _ (ne_of_gt (hwPos m))] at h2
    have h3 : |ev k| ≤ 1 := by nlinarith
    exact le_trans (le_abs_self _) h3
  -- Step 2: Every eigenvalue μ satisfies μ ≤ μ², hence μ ≤ 0 ∨ μ = 1.
  have hev_cases : ∀ k : α, ev k ≤ 0 ∨ ev k = 1 := by
    intro k
    let v : α → ℝ := (b k).ofLp
    have hBv : B.mulVec v = ev k • v := hHerm.mulVec_eigenvectorBasis k
    have hnorm_sq : (∑ i, v i ^ 2) = 1 := by
      have hn : ‖b k‖ ^ 2 = 1 := by rw [b.orthonormal.1 k, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [Real.norm_eq_abs, sq_abs, v] using hn
    have hgap_k := hGap v
    have hlhs : (∑ i, ∑ j, v i * B i j * v j) = ev k := by
      calc (∑ i, ∑ j, v i * B i j * v j)
          = ∑ i, v i * (B.mulVec v i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, v i * (ev k * v i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hBv, Pi.smul_apply, smul_eq_mul]
        _ = ev k * ∑ i, v i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ev k := by rw [hnorm_sq, mul_one]
    have hrhs : (∑ i, (B.mulVec v i) ^ 2) = (ev k) ^ 2 := by
      calc (∑ i, (B.mulVec v i) ^ 2)
          = ∑ i, (ev k * v i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hBv, Pi.smul_apply, smul_eq_mul]
        _ = (ev k) ^ 2 * ∑ i, v i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (ev k) ^ 2 := by rw [hnorm_sq, mul_one]
    rw [hlhs, hrhs] at hgap_k
    have hle1 := hev_le_one k
    by_cases hpos : ev k ≤ 0
    · exact Or.inl hpos
    · right
      nlinarith
  -- Step 3: If ev k = 1, then b k is a scalar multiple of w (by star-connectedness at i₀).
  have heig_one_prop : ∀ k : α, ev k = 1 → ∃ c : ℝ, ∀ i, (b k).ofLp i = c * w i := by
    intro k hk1
    let v : α → ℝ := (b k).ofLp
    have hBv : B.mulVec v = v := by
      have := hHerm.mulVec_eigenvectorBasis k
      dsimp only [ev] at hk1
      rw [hk1, one_smul] at this
      exact this
    have hnonempty : (Finset.univ : Finset α).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun i => v i / w i) hnonempty
    set c : ℝ := v m / w m
    let z : α → ℝ := fun i => c * w i - v i
    have hz_nonneg : ∀ i, 0 ≤ z i := by
      intro i
      have hi := hm_max i (Finset.mem_univ i)
      have hi' : v i ≤ c * w i := (div_le_iff₀ (hwPos i)).mp hi
      dsimp only [z]; linarith
    have hzm : z m = 0 := by
      dsimp only [z, c]
      rw [div_mul_cancel₀ _ (ne_of_gt (hwPos m)), sub_self]
    have hBz : B.mulVec z = z := by
      ext i
      have h1 : B.mulVec z i = c * B.mulVec w i - B.mulVec v i := by
        simp only [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, congr_fun hBw i, congr_fun hBv i]
    have hzero_neighbor : ∀ a j, z a = 0 → 0 < B a j → z j = 0 := by
      intro a j hza hBaj
      have hsum0 : (∑ l, B a l * z l) = 0 := by
        have := congr_fun hBz a
        rw [hza] at this
        exact this
      have hterm0 : B a j * z j = 0 := by
        have hnonneg_all : ∀ l ∈ (Finset.univ : Finset α), 0 ≤ B a l * z l :=
          fun l _ => mul_nonneg (hNonneg a l) (hz_nonneg l)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg_all).mp hsum0 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hBaj)
    have hzi₀ : z i₀ = 0 := by
      by_cases hm : m = i₀
      · rwa [← hm]
      · have hBmi₀ : 0 < B m i₀ := by
          have hsym : B m i₀ = B i₀ m := congr_fun (congr_fun hSymm.eq i₀) m
          rw [hsym]; exact hStar m hm
        exact hzero_neighbor m i₀ hzm hBmi₀
    refine ⟨c, fun i => ?_⟩
    have hzi : z i = 0 := by
      by_cases hi : i = i₀
      · rwa [hi]
      · exact hzero_neighbor i₀ i hzi₀ (hStar i hi)
    dsimp only [z] at hzi
    linarith
  -- Step 4: Expand y in the orthonormal eigenbasis b.
  intro y hwy
  let yE : EuclideanSpace ℝ α := WithLp.toLp 2 y
  have hy_expand : ∀ i, y i = ∑ k, b.repr yE k * (b k).ofLp i := by
    intro i
    have h := b.sum_repr' yE
    have hi := congrArg (fun z : EuclideanSpace ℝ α => z.ofLp i) h
    simp only [yE, b.repr_apply_apply]
    simpa [yE] using hi.symm
  have hBy_expand : ∀ i, B.mulVec y i = ∑ k, (b.repr yE k * ev k) * (b k).ofLp i := by
    intro i
    calc B.mulVec y i
        = ∑ j, B i j * ∑ k, b.repr yE k * (b k).ofLp j := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => by rw [hy_expand j]
      _ = ∑ k, b.repr yE k * ∑ j, B i j * (b k).ofLp j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k, (b.repr yE k * ev k) * (b k).ofLp i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hBk := congr_fun (hHerm.mulVec_eigenvectorBasis k) i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hBk
          rw [hBk]; ring
  have hquad_eq : (∑ i, ∑ j, y i * B i j * y j) = ∑ k, ev k * (b.repr yE k) ^ 2 := by
    calc (∑ i, ∑ j, y i * B i j * y j)
        = ∑ i, y i * B.mulVec y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, (∑ l, b.repr yE l * (b l).ofLp i) *
            (∑ k, (b.repr yE k * ev k) * (b k).ofLp i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hy_expand i, hBy_expand i]
      _ = ∑ l, ∑ k, b.repr yE l * (b.repr yE k * ev k) *
            (∑ i, (b l).ofLp i * (b k).ofLp i) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k, ev k * (b.repr yE k) ^ 2 := by
          have hortho : ∀ l k : α, (∑ i, (b l).ofLp i * (b k).ofLp i) = if l = k then 1 else 0 := by
            intro l k
            have h := orthonormal_iff_ite.mp b.orthonormal l k
            rw [EuclideanSpace.inner_eq_star_dotProduct] at h
            simpa [dotProduct, mul_comm] using h
          simp_rw [hortho]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
  rw [hquad_eq]
  refine Finset.sum_nonpos fun k _ => ?_
  rcases hev_cases k with hle0 | hk1
  · exact mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg _)
  · obtain ⟨c, hc⟩ := heig_one_prop k hk1
    have hrepr0 : b.repr yE k = 0 := by
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, yE]
      calc (∑ i, y i * (b k).ofLp i)
          = ∑ i, y i * (c * w i) := Finset.sum_congr rfl fun i _ => by rw [hc i]
        _ = c * ∑ i, w i * y i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hwy, mul_zero]
    rw [hrepr0]; norm_num

/-- Lifting `normalized_step` to a symmetric nonnegative matrix `A` with an active set `S`. -/
private lemma active_inductive_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hSymm : ∀ i j, A i j = A j i) (hNonneg : ∀ i j, 0 ≤ A i j)
    (S : Finset ι) (hInact : ∀ i, i ∉ S → ∀ j, A i j = 0)
    (hRowPos : ∀ i ∈ S, 0 < ∑ j, A i j)
    (i₀ : ι) (hi₀ : i₀ ∈ S) (hStar : ∀ i ∈ S, i ≠ i₀ → 0 < A i₀ i)
    (hGap : ∀ x : ι → ℝ, quadForm A x ≤ ∑ i ∈ S, (∑ j, A i j * x j) ^ 2 / (∑ j, A i j)) :
    AtMostOnePosEig A := by
  let r : ι → ℝ := fun i => ∑ j, A i j
  -- Define B on S by B_{i,j} = A_{i,j} / sqrt(r_i * r_j)
  let B : Matrix S S ℝ := fun i j => A i.1 j.1 / (Real.sqrt (r i.1) * Real.sqrt (r j.1))
  let w : S → ℝ := fun i => Real.sqrt (r i.1)
  have hrPos : ∀ i : S, 0 < r i.1 := fun i => hRowPos i.1 i.2
  have hwPos : ∀ i : S, 0 < w i := fun i => Real.sqrt_pos.mpr (hrPos i)
  have hB_symm : B.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    dsimp only [B]
    rw [hSymm j.1 i.1, mul_comm (Real.sqrt (r j.1))]
  have hB_nonneg : ∀ i j : S, 0 ≤ B i j := fun i j =>
    div_nonneg (hNonneg i.1 j.1) (mul_nonneg (le_of_lt (hwPos i)) (le_of_lt (hwPos j)))
  have hSumS : ∀ i : ι, (∑ j, A i j) = ∑ j : S, A i j.1 := by
    intro i
    rw [Finset.sum_coe_sort S (fun j => A i j)]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    rw [hSymm i j, hInact j hj i]
  have hBw : B.mulVec w = w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, B, w]
    have h1 : ∀ j : S, A i.1 j.1 / (Real.sqrt (r i.1) * Real.sqrt (r j.1)) * Real.sqrt (r j.1) =
        A i.1 j.1 / Real.sqrt (r i.1) := by
      intro j
      have hj : Real.sqrt (r j.1) ≠ 0 := ne_of_gt (hwPos j)
      field_simp [hj]
    simp_rw [h1, ← Finset.sum_div, ← hSumS i.1]
    have hi : Real.sqrt (r i.1) ≠ 0 := ne_of_gt (hwPos i)
    have hsq : Real.sqrt (r i.1) ^ 2 = r i.1 := Real.sq_sqrt (le_of_lt (hrPos i))
    field_simp [hi]
    exact hsq.symm
  have hB_star : ∀ i : S, i ≠ ⟨i₀, hi₀⟩ → 0 < B ⟨i₀, hi₀⟩ i := by
    intro i hi
    have hi' : i.1 ≠ i₀ := fun h => hi (Subtype.ext h)
    exact div_pos (hStar i.1 i.2 hi') (mul_pos (hwPos ⟨i₀, hi₀⟩) (hwPos i))
  have hB_gap : ∀ y : S → ℝ, (∑ i : S, ∑ j : S, y i * B i j * y j) ≤ ∑ i : S, (B.mulVec y i) ^ 2 := by
    intro y
    let x : ι → ℝ := fun k => if hk : k ∈ S then y ⟨k, hk⟩ / Real.sqrt (r k) else 0
    have hgap_x := hGap x
    have hlhs : quadForm A x = ∑ i : S, ∑ j : S, y i * B i j * y j := by
      unfold quadForm
      have hsub1 : (∑ i, ∑ j, x i * A i j * x j) = ∑ i ∈ S, ∑ j ∈ S, x i * A i j * x j := by
        calc (∑ i, ∑ j, x i * A i j * x j)
            = ∑ i ∈ S, ∑ j, x i * A i j * x j := by
              symm
              refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
              refine Finset.sum_eq_zero fun j _ => by simp [x, hi]
          _ = ∑ i ∈ S, ∑ j ∈ S, x i * A i j * x j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [x, hj]
      rw [hsub1, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [x, i.2, j.2, ↓reduceDIte, B]
      ring
    have hrhs : (∑ i ∈ S, (∑ j, A i j * x j) ^ 2 / r i) = ∑ i : S, (B.mulVec y i) ^ 2 := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hAx : (∑ j, A i.1 j * x j) = Real.sqrt (r i.1) * B.mulVec y i := by
        have hsub : (∑ j, A i.1 j * x j) = ∑ j : S, A i.1 j.1 * x j.1 := by
          rw [Finset.sum_coe_sort S (fun j => A i.1 j * x j)]
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [x, hj]
        rw [hsub]
        simp only [Matrix.mulVec, dotProduct, B, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [x, j.2, ↓reduceDIte]
        have hi : Real.sqrt (r i.1) ≠ 0 := ne_of_gt (hwPos i)
        field_simp [hi]
      rw [hAx, mul_pow, Real.sq_sqrt (le_of_lt (hrPos i))]
      have hri : r i.1 ≠ 0 := ne_of_gt (hrPos i)
      field_simp [hri]
    rw [← hlhs, ← hrhs]
    exact hgap_x
  have hstep := normalized_step B hB_symm hB_nonneg w hwPos hBw ⟨i₀, hi₀⟩ hB_star hB_gap
  refine ⟨fun i => if i ∈ S then r i else 0, fun x hx => ?_⟩
  let y : S → ℝ := fun i => Real.sqrt (r i.1) * x i.1
  have hwy : (∑ i : S, w i * y i) = 0 := by
    have h1 : (∑ i : S, w i * y i) = ∑ i ∈ S, r i * x i := by
      rw [← Finset.sum_coe_sort S (fun i => r i * x i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w, y]
      rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (hrPos i))]
    rw [h1]
    have h3 : (∑ i ∈ S, (if i ∈ S then r i else 0) * x i) = ∑ i ∈ S, r i * x i :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [← h3]
    have h4 : (∑ i ∈ S, (if i ∈ S then r i else 0) * x i) =
        ∑ i, (if i ∈ S then r i else 0) * x i :=
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hi]
    rw [h4, hx]
  have hle := hstep y hwy
  have hquad : (∑ i, ∑ j, x i * A i j * x j) = ∑ i : S, ∑ j : S, y i * B i j * y j := by
    have hfull : (∑ i, ∑ j, x i * A i j * x j) = ∑ i ∈ S, ∑ j ∈ S, x i * A i j * x j := by
      calc (∑ i, ∑ j, x i * A i j * x j)
          = ∑ i ∈ S, ∑ j, x i * A i j * x j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hInact i hi j]; ring
        _ = ∑ i ∈ S, ∑ j ∈ S, x i * A i j * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
            rw [hSymm i j, hInact j hj i]; ring
    rw [hfull, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [y, B]
    have hi : Real.sqrt (r i.1) ≠ 0 := ne_of_gt (hwPos i)
    have hj : Real.sqrt (r j.1) ≠ 0 := ne_of_gt (hwPos j)
    field_simp [hi, hj]
  rw [hquad]
  exact hle

/-! ### Part 2: Finite Matroids, Contraction, and Parallelism -/

/-- A finite matroid on `Fin n`, specified by its family of independent sets. -/
private structure FinMatroid (n : ℕ) where
  indep : Finset (Fin n) → Prop
  empty_indep : indep ∅
  subset_indep : ∀ {I J}, indep J → I ⊆ J → indep I
  aug : ∀ {I J}, indep I → indep J → I.card < J.card →
    ∃ x ∈ J, x ∉ I ∧ indep (insert x I)

/-- Contraction of a non-loop `e` in a finite matroid on `Fin (n + 1)`. -/
private def FinMatroid.contract {n : ℕ} (M : FinMatroid (n + 1)) (e : Fin (n + 1))
    (he : M.indep {e}) : FinMatroid n where
  indep I := M.indep (insert e (I.map e.succAboveEmb))
  empty_indep := by simpa using he
  subset_indep {I J} hJ hIJ := M.subset_indep hJ (Finset.insert_subset_insert e (Finset.map_subset_map.mpr hIJ))
  aug {I J} hI hJ hlt := by
    have heI : e ∉ I.map e.succAboveEmb := by
      simp only [Finset.mem_map, Fin.succAboveEmb_apply]
      rintro ⟨x, _, hx⟩
      exact Fin.succAbove_ne e x hx
    have heJ : e ∉ J.map e.succAboveEmb := by
      simp only [Finset.mem_map, Fin.succAboveEmb_apply]
      rintro ⟨x, _, hx⟩
      exact Fin.succAbove_ne e x hx
    have hcard : (insert e (I.map e.succAboveEmb)).card < (insert e (J.map e.succAboveEmb)).card := by
      rw [Finset.card_insert_of_notMem heI, Finset.card_insert_of_notMem heJ,
          Finset.card_map, Finset.card_map]
      omega
    obtain ⟨y, hyJ, hyI, hind⟩ := M.aug hI hJ hcard
    have hye : y ≠ e := by rintro rfl; exact hyI (Finset.mem_insert_self y _)
    have hyJ' : y ∈ J.map e.succAboveEmb := (Finset.mem_insert.mp hyJ).resolve_left hye
    obtain ⟨x, hxJ, rfl⟩ := Finset.mem_map.mp hyJ'
    refine ⟨x, hxJ, fun hxI => hyI (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxI, rfl⟩)), ?_⟩
    simpa [Finset.map_insert, Finset.insert_comm] using hind

/-- Parallelism on non-loops of a finite matroid is transitive. -/
private lemma FinMatroid.parallel_trans {n : ℕ} (M : FinMatroid n) {a b c : Fin n}
    (ha : M.indep {a}) (hb : M.indep {b}) (hc : M.indep {c})
    (hab : ¬ (a ≠ b ∧ M.indep {a, b})) (hbc : ¬ (b ≠ c ∧ M.indep {b, c})) :
    ¬ (a ≠ c ∧ M.indep {a, c}) := by
  rintro ⟨hac, hind_ac⟩
  have hba : b ≠ a := by
    rintro rfl; exact hbc ⟨hac, hind_ac⟩
  have hbc_ne : b ≠ c := by
    rintro rfl
    rw [Finset.pair_comm] at hind_ac
    exact hab ⟨hac, by rwa [Finset.pair_comm]⟩
  have hcard : ({b} : Finset (Fin n)).card < ({a, c} : Finset (Fin n)).card := by
    rw [Finset.card_singleton, Finset.card_pair hac]
    omega
  obtain ⟨x, hxac, _, hind_xb⟩ := M.aug hb hind_ac hcard
  rcases Finset.mem_insert.mp hxac with rfl | hxc
  · exact hab ⟨hba.symm, hind_xb⟩
  · have hxc' : x = c := Finset.mem_singleton.mp hxc
    subst hxc'
    rw [Finset.pair_comm] at hind_xb
    exact hbc ⟨hbc_ne, hind_xb⟩

/-! ### Part 3: The Homogenized Independent-Set Hessian and Lorentzian Induction -/

/-- Falling factorial `a! / (a - k)!` for `k ≤ a`, and `0` for `k > a`. -/
private def descFact (a k : ℕ) : ℝ :=
  if k ≤ a then ((Nat.descFactorial a k : ℕ) : ℝ) else 0

private lemma descFact_zero (a : ℕ) : descFact a 0 = 1 := by
  simp [descFact]

private lemma descFact_succ (a k : ℕ) :
    descFact a (k + 1) = descFact a k * ((a : ℝ) - (k : ℝ)) := by
  by_cases h : k + 1 ≤ a
  · have hk : k ≤ a := Nat.le_of_succ_le h
    simp only [descFact, h, hk, ↓reduceIte, Nat.descFactorial_succ]
    push_cast [hk]
    ring
  · by_cases hk : k ≤ a
    · have ha : a = k := by omega
      subst ha
      simp [descFact]
    · simp [descFact, h, hk]

private lemma descFact_pos {a k : ℕ} (h : k ≤ a) : 0 < descFact a k := by
  simp only [descFact, h, ↓reduceIte, Nat.cast_pos]
  exact Nat.descFactorial_pos.mpr h

/-- Value of `(∂₀)^r P_M` at the all-ones vector `1`. -/
private noncomputable def valAtOne {n : ℕ} (M : FinMatroid n) (r : ℕ) : ℝ :=
  by
    classical
    exact ∑ I : Finset (Fin n), if M.indep I then descFact (n - I.card) r else 0

/-- Hessian matrix of `(∂₀)^r P_M` at `1`, indexed by `Option (Fin n)` where `none` is `x₀`
and `some e` is `x_e`. -/
private noncomputable def matroidHess {n : ℕ} (M : FinMatroid n) (r : ℕ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  fun i j =>
    match i, j with
    | none, none => valAtOne M (r + 2)
    | none, some e =>
        by
          classical
          exact if M.indep {e} then
            ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then descFact (n - I.card) (r + 1) else 0
          else 0
    | some e, none =>
        by
          classical
          exact if M.indep {e} then
            ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then descFact (n - I.card) (r + 1) else 0
          else 0
    | some e, some f =>
        by
          classical
          exact if e ≠ f then
            ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I ∧ f ∈ I then descFact (n - I.card) r else 0
          else 0

private lemma matroidHess_symm {n : ℕ} (M : FinMatroid n) (r : ℕ) :
    ∀ i j, matroidHess M r i j = matroidHess M r j i := by
  intro i j
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · rename_i e f
    simp only [matroidHess]
    by_cases hef : e = f
    · simp [hef]
    · have hfe : f ≠ e := Ne.symm hef
      rw [ite_pos hef, ite_pos hfe]
      refine Finset.sum_congr rfl fun I _ => by
        classical
        by_cases h1 : M.indep I ∧ e ∈ I ∧ f ∈ I
        · have h2 : M.indep I ∧ f ∈ I ∧ e ∈ I := ⟨h1.1, h1.2.2, h1.2.1⟩
          rw [ite_pos h1, ite_pos h2]
        · have h2 : ¬ (M.indep I ∧ f ∈ I ∧ e ∈ I) := fun h => h1 ⟨h.1, h.2.2, h.2.1⟩
          rw [ite_neg h1, ite_neg h2]

private lemma matroidHess_nonneg {n : ℕ} (M : FinMatroid n) (r : ℕ) :
    ∀ i j, 0 ≤ matroidHess M r i j := by
  have hdf : ∀ a k, 0 ≤ descFact a k := fun a k => by
    unfold descFact; split_ifs <;> positivity
  intro i j
  cases i <;> cases j
  · simp only [matroidHess, valAtOne]
    exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact hdf _ _; exact le_rfl]
  · simp only [matroidHess]
    split_ifs
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact hdf _ _; exact le_rfl]
    · exact le_rfl
  · simp only [matroidHess]
    split_ifs
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact hdf _ _; exact le_rfl]
    · exact le_rfl
  · simp only [matroidHess]
    split_ifs
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact hdf _ _; exact le_rfl]
    · exact le_rfl

open scoped Classical in
/-- Contraction bijection for sums over independent sets containing `e`. -/
private lemma sum_indep_mem_eq_contract {n : ℕ} (M : FinMatroid (n + 1)) (e : Fin (n + 1))
    (he : M.indep {e}) (g : Finset (Fin (n + 1)) → ℝ) :
    (∑ I : Finset (Fin (n + 1)), if M.indep I ∧ e ∈ I then g I else 0) =
      ∑ J : Finset (Fin n),
        if (M.contract e he).indep J then g (insert e (J.map e.succAboveEmb)) else 0 := by
  classical
  symm
  refine Finset.sum_bij_ne_zero (fun J _ _ => insert e (J.map e.succAboveEmb)) ?_ ?_ ?_ ?_
  · intro J _ _; exact Finset.mem_univ _
  · intro J₁ _ h₁ J₂ _ h₂ hEq
    have hsub : J₁.map e.succAboveEmb = J₂.map e.succAboveEmb := by
      have h1 : e ∉ J₁.map e.succAboveEmb := by
        simp only [Finset.mem_map, Fin.succAboveEmb_apply]
        rintro ⟨x, _, hx⟩; exact Fin.succAbove_ne e x hx
      have h2 : e ∉ J₂.map e.succAboveEmb := by
        simp only [Finset.mem_map, Fin.succAboveEmb_apply]
        rintro ⟨x, _, hx⟩; exact Fin.succAbove_ne e x hx
      have := congrArg (Finset.erase · e) hEq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    exact Finset.map_injective e.succAboveEmb hsub
  · intro I _ hI
    have hcond : M.indep I ∧ e ∈ I := by
      by_contra hc; simp [hc] at hI
    let J : Finset (Fin n) := (I.erase e).preimage e.succAbove (Fin.succAbove_right_injective.injOn)
    have hmap : insert e (J.map e.succAboveEmb) = I := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply, J, Finset.mem_preimage,
        Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨x, ⟨_, hx⟩, rfl⟩)
        · exact hcond.2
        · exact hx
      · intro hy
        by_cases hye : y = e
        · exact Or.inl hye
        · right
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hye
          exact ⟨x, ⟨hye, hy⟩, rfl⟩
    refine ⟨J, Finset.mem_univ J, ?_, hmap⟩
    have hindJ : (M.contract e he).indep J := by
      show M.indep (insert e (J.map e.succAboveEmb))
      rw [hmap]; exact hcond.1
    rw [ite_pos hindJ, hmap]
    simpa [hcond] using hI
  · intro J _ hJ
    have hindJ : (M.contract e he).indep J := by
      by_contra hc; simp [hc] at hJ
    have hcond : M.indep (insert e (J.map e.succAboveEmb)) ∧ e ∈ insert e (J.map e.succAboveEmb) :=
      ⟨hindJ, Finset.mem_insert_self e _⟩
    simp [hindJ, hcond]

private lemma card_insert_succAbove {n : ℕ} (e : Fin (n + 1)) (J : Finset (Fin n)) :
    (insert e (J.map e.succAboveEmb)).card = J.card + 1 := by
  have heJ : e ∉ J.map e.succAboveEmb := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply]
    rintro ⟨x, _, hx⟩; exact Fin.succAbove_ne e x hx
  rw [Finset.card_insert_of_notMem heJ, Finset.card_map]

/-- Lifting a vector on `Option (Fin n)` by deleting coordinate `some e` from `Option (Fin (n+1))`. -/
private def restrictVec {n : ℕ} (e : Fin (n + 1)) (x : Option (Fin (n + 1)) → ℝ) :
    Option (Fin n) → ℝ
  | none => x none
  | some j => x (some (e.succAbove j))

/-- The `(0, 0)`-row identity relating `matroidHess (M.contract e he)` to `matroidHess M`. -/
private lemma matroidHess_contract_apply {n : ℕ} (M : FinMatroid (n + 1)) (r : ℕ)
    (e : Fin (n + 1)) (he : M.indep {e}) :
    (matroidHess (M.contract e he) r none none = matroidHess M r none (some e) -
      0 + 0 → True) ∧
    (∀ i j : Option (Fin n),
      matroidHess (M.contract e he) r i j =
        match i, j with
        | none, none =>
            by
              classical
              exact ∑ I : Finset (Fin (n + 1)),
                if M.indep I ∧ e ∈ I then descFact (n + 1 - I.card) (r + 2) else 0
        | none, some f =>
            by
              classical
              exact ∑ I : Finset (Fin (n + 1)),
                if M.indep I ∧ e ∈ I ∧ e.succAbove f ∈ I then descFact (n + 1 - I.card) (r + 1) else 0
        | some f, none =>
            by
              classical
              exact ∑ I : Finset (Fin (n + 1)),
                if M.indep I ∧ e ∈ I ∧ e.succAbove f ∈ I then descFact (n + 1 - I.card) (r + 1) else 0
        | some f, some g =>
            by
              classical
              exact if f ≠ g then
                ∑ I : Finset (Fin (n + 1)),
                  if M.indep I ∧ e ∈ I ∧ e.succAbove f ∈ I ∧ e.succAbove g ∈ I then
                    descFact (n + 1 - I.card) r
                  else 0
              else 0) := by
  classical
  refine ⟨fun _ => trivial, fun i j => ?_⟩
  cases i <;> cases j
  · -- (none, none)
    simp only [matroidHess, valAtOne]
    rw [sum_indep_mem_eq_contract M e he]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hJ
    · rw [card_insert_succAbove, Nat.succ_sub_succ]
    · rfl
  · -- (none, some f)
    rename_i f
    simp only [matroidHess]
    by_cases hf : (M.contract e he).indep {f}
    · rw [ite_pos hf]
      have hnest : (∑ I : Finset (Fin (n + 1)),
            if M.indep I ∧ e ∈ I ∧ e.succAbove f ∈ I then descFact (n + 1 - I.card) (r + 1) else 0) =
          ∑ I : Finset (Fin (n + 1)),
            if M.indep I ∧ e ∈ I then
              (if e.succAbove f ∈ I then descFact (n + 1 - I.card) (r + 1) else 0)
            else 0 :=
        Finset.sum_congr rfl fun I _ => by split_ifs <;> tauto
      rw [hnest, sum_indep_mem_eq_contract M e he]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hmem : e.succAbove f ∈ insert e (J.map e.succAboveEmb) ↔ f ∈ J := by
        simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
        constructor
        · rintro (h | ⟨x, hx, hEq⟩)
          · exact (Fin.succAbove_ne e f h).elim
          · rwa [Fin.succAbove_right_injective hEq] at hx
        · intro h; exact Or.inr ⟨f, h, rfl⟩
      by_cases hJ : (M.contract e he).indep J
      · by_cases hfJ : f ∈ J
        · simp [hJ, hfJ, hmem.mpr hfJ]
        · have h2 : e.succAbove f ∉ insert e (J.map e.succAboveEmb) := fun h => hfJ (hmem.mp h)
          simp [hJ, hfJ, h2]
      · simp [hJ]
    · rw [ite_neg hf]
      symm
      refine Finset.sum_eq_zero fun I _ => ?_
      split_ifs with hI
      · exfalso; apply hf
        show M.indep (insert e (({f} : Finset (Fin n)).map e.succAboveEmb))
        refine M.subset_indep hI.1 ?_
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_singleton, Fin.succAboveEmb_apply] at hy
        rcases hy with rfl | ⟨x, rfl, rfl⟩
        · exact hI.2.1
        · exact hI.2.2
      · rfl
  · -- (some f, none)
    rename_i f
    simp only [matroidHess]
    by_cases hf : (M.contract e he).indep {f}
    · rw [ite_pos hf]
      have hnest : (∑ I : Finset (Fin (n + 1)),
            if M.indep I ∧ e ∈ I ∧ e.succAbove f ∈ I then descFact (n + 1 - I.card) (r + 1) else 0) =
          ∑ I : Finset (Fin (n + 1)),
            if M.indep I ∧ e ∈ I then
              (if e.succAbove f ∈ I then descFact (n + 1 - I.card) (r + 1) else 0)
            else 0 :=
        Finset.sum_congr rfl fun I _ => by split_ifs <;> tauto
      rw [hnest, sum_indep_mem_eq_contract M e he]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hmem : e.succAbove f ∈ insert e (J.map e.succAboveEmb) ↔ f ∈ J := by
        simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
        constructor
        · rintro (h | ⟨x, hx, hEq⟩)
          · exact (Fin.succAbove_ne e f h).elim
          · rwa [Fin.succAbove_right_injective hEq] at hx
        · intro h; exact Or.inr ⟨f, h, rfl⟩
      by_cases hJ : (M.contract e he).indep J
      · by_cases hfJ : f ∈ J
        · simp [hJ, hfJ, hmem.mpr hfJ]
        · have h2 : e.succAbove f ∉ insert e (J.map e.succAboveEmb) := fun h => hfJ (hmem.mp h)
          simp [hJ, hfJ, h2]
      · simp [hJ]
    · rw [ite_neg hf]
      symm
      refine Finset.sum_eq_zero fun I _ => ?_
      split_ifs with hI
      · exfalso; apply hf
        show M.indep (insert e (({f} : Finset (Fin n)).map e.succAboveEmb))
        refine M.subset_indep hI.1 ?_
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_singleton, Fin.succAboveEmb_apply] at hy
        rcases hy with rfl | ⟨x, rfl, rfl⟩
        · exact hI.2.1
        · exact hI.2.2
      · rfl
  · -- (some f, some g)
    rename_i f g
    simp only [matroidHess]
    by_cases hfg : f ≠ g
    · rw [ite_pos hfg, ite_pos hfg]
      have hnest : (∑ I : Finset (Fin (n + 1)),
            if M.indep I ∧ e ∈ I ∧ e.succAbove f ∈ I ∧ e.succAbove g ∈ I then
              descFact (n + 1 - I.card) r else 0) =
          ∑ I : Finset (Fin (n + 1)),
            if M.indep I ∧ e ∈ I then
              (if e.succAbove f ∈ I ∧ e.succAbove g ∈ I then descFact (n + 1 - I.card) r else 0)
            else 0 :=
        Finset.sum_congr rfl fun I _ => by split_ifs <;> tauto
      rw [hnest, sum_indep_mem_eq_contract M e he]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hmem : ∀ u : Fin n, e.succAbove u ∈ insert e (J.map e.succAboveEmb) ↔ u ∈ J := by
        intro u
        simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
        constructor
        · rintro (h | ⟨x, hx, hEq⟩)
          · exact (Fin.succAbove_ne e u h).elim
          · rwa [Fin.succAbove_right_injective hEq] at hx
        · intro h; exact Or.inr ⟨u, h, rfl⟩
      by_cases hJ : (M.contract e he).indep J
      · by_cases hfgJ : f ∈ J ∧ g ∈ J
        · have h2 : e.succAbove f ∈ insert e (J.map e.succAboveEmb) ∧
              e.succAbove g ∈ insert e (J.map e.succAboveEmb) :=
            ⟨(hmem f).mpr hfgJ.1, (hmem g).mpr hfgJ.2⟩
          simp [hJ, hfgJ.1, hfgJ.2, h2]
        · simp [hJ, hfgJ]
      · simp [hJ]
    · rw [ite_neg hfg, ite_neg hfg]

private noncomputable def unSuccAbove {m : ℕ} (e f : Fin (m + 1)) (hfe : f ≠ e) : Fin m :=
  (Fin.exists_succAbove_eq hfe).choose

private lemma succAbove_unSuccAbove {m : ℕ} (e f : Fin (m + 1)) (hfe : f ≠ e) :
    e.succAbove (unSuccAbove e f hfe) = f :=
  (Fin.exists_succAbove_eq hfe).choose_spec

private lemma unSuccAbove_succAbove {m : ℕ} (e : Fin (m + 1)) (u : Fin m)
    (hne : e.succAbove u ≠ e) : unSuccAbove e (e.succAbove u) hne = u :=
  Fin.succAbove_right_injective (succAbove_unSuccAbove e (e.succAbove u) hne)

/-- Euler identity 1: `(n - r - 2) * (matroidHess M r) i j` equals the sum of the
`∂₀` Hessian and the contracted Hessians. -/
private lemma euler_quad_identity {n : ℕ} (M : FinMatroid n) (r : ℕ) (hd : 3 ≤ n - r)
    (x : Option (Fin n) → ℝ) :
    ((n - r - 2 : ℕ) : ℝ) * quadForm (matroidHess M r) x =
      quadForm (matroidHess M (r + 1)) x +
        match n, M, x with
        | 0, _, _ => 0
        | m + 1, M', x' =>
            by
              classical
              exact ∑ e : Fin (m + 1),
                if he : M'.indep {e} then
                  quadForm (matroidHess (M'.contract e he) r) (restrictVec e x')
                else 0 := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    have hd_cast : ((m + 1 - r - 2 : ℕ) : ℝ) = (m + 1 : ℝ) - (r : ℝ) - 2 := by
      have : r + 2 ≤ m + 1 := by omega
      rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
    -- Prove term-by-term for each pair (i, j) ∈ Option (Fin (m+1)) × Option (Fin (m+1))!
    have hcoeff : ∀ i j : Option (Fin (m + 1)),
        ((m + 1 - r - 2 : ℕ) : ℝ) * matroidHess M r i j =
          matroidHess M (r + 1) i j +
            ∑ e : Fin (m + 1),
              if he : M.indep {e} then
                match i, j with
                | none, none => matroidHess (M.contract e he) r none none
                | none, some f =>
                    if hfe : f ≠ e then
                      matroidHess (M.contract e he) r none (some (unSuccAbove e f hfe))
                    else 0
                | some f, none =>
                    if hfe : f ≠ e then
                      matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) none
                    else 0
                | some f, some g =>
                    if hfe : f ≠ e then
                      if hge : g ≠ e then
                        matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) (some (unSuccAbove e g hge))
                      else 0
                    else 0
              else 0 := by
      -- Even simpler: prove the quadratic form identity directly by expanding each term!
      -- Let's check: for any I, card I = ∑ e, if e ∈ I then 1 else 0.
      intro i j
      have hpa : ∀ (e f : Fin (m + 1)) (hfe : f ≠ e), e.succAbove (unSuccAbove e f hfe) = f :=
        fun e f hfe => succAbove_unSuccAbove e f hfe
      cases i <;> cases j
      · -- (none, none)
        have hsum_e : (∑ e : Fin (m + 1), if he : M.indep {e} then
              matroidHess (M.contract e he) r none none else 0) =
            ∑ I : Finset (Fin (m + 1)),
              if M.indep I then (I.card : ℝ) * descFact (m + 1 - I.card) (r + 2) else 0 := by
          have h1 : ∀ e : Fin (m + 1), (if he : M.indep {e} then
                matroidHess (M.contract e he) r none none else 0) =
              ∑ I : Finset (Fin (m + 1)),
                if M.indep I ∧ e ∈ I then descFact (m + 1 - I.card) (r + 2) else 0 := by
            intro e
            split_ifs with he
            · exact (matroidHess_contract_apply M r e he).2 none none
            · symm
              refine Finset.sum_eq_zero fun I _ => ?_
              split_ifs with hI
              · exact (he (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2))).elim
              · rfl
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hI : M.indep I
          · simp only [hI, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
          · simp [hI]
        rw [hsum_e]
        simp only [matroidHess, valAtOne]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hI : M.indep I
        · simp only [hI, ↓reduceIte]
          have h3 : r + 1 + 2 = r + 2 + 1 := by omega
          rw [h3, descFact_succ (m + 1 - I.card) (r + 2)]
          have hI_le : I.card ≤ m + 1 := le_trans (Finset.card_le_univ I) (by simp)
          have hcast : ((m + 1 - I.card : ℕ) : ℝ) = (m + 1 : ℝ) - (I.card : ℝ) := by
            rw [Nat.cast_sub hI_le]; push_cast; ring
          rw [hcast, hd_cast]
          push_cast; ring
        · simp [hI]
      · -- (none, some f)
        rename_i f
        by_cases hf : M.indep {f}
        · have hsum_e : (∑ e : Fin (m + 1), if he : M.indep {e} then
                if hfe : f ≠ e then matroidHess (M.contract e he) r none (some (unSuccAbove e f hfe)) else 0
                else 0) =
              ∑ I : Finset (Fin (m + 1)),
                if M.indep I ∧ f ∈ I then ((I.card : ℝ) - 1) * descFact (m + 1 - I.card) (r + 1) else 0 := by
            have h1 : ∀ e : Fin (m + 1), (if he : M.indep {e} then
                  if hfe : f ≠ e then matroidHess (M.contract e he) r none (some (unSuccAbove e f hfe)) else 0
                  else 0) =
                ∑ I : Finset (Fin (m + 1)),
                  if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then descFact (m + 1 - I.card) (r + 1) else 0 := by
              intro e
              by_cases he : M.indep {e}
              · rw [dite_pos he]
                by_cases hfe : f ≠ e
                · rw [dite_pos hfe, (matroidHess_contract_apply M r e he).2 none (some (unSuccAbove e f hfe))]; dsimp only; rw [hpa e f hfe]
                  refine Finset.sum_congr rfl fun I _ => ?_
                  have hne : e ≠ f := Ne.symm hfe
                  by_cases hc : M.indep I ∧ e ∈ I ∧ f ∈ I
                  · have hc' : M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f := ⟨hc.1, hc.2.2, hc.2.1, hne⟩
                    simp [hc, hc']
                  · have hc' : ¬ (M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f) := fun h => hc ⟨h.1, h.2.2.1, h.2.1⟩
                    simp [hc, hc']
                · rw [dite_neg hfe]
                  have hef : e = f := (not_ne_iff.mp hfe).symm
                  symm; refine Finset.sum_eq_zero fun I _ => by simp [hef]
              · rw [dite_neg he]
                symm
                refine Finset.sum_eq_zero fun I _ => ?_
                split_ifs with hI
                · exact (he (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.2.1))).elim
                · rfl
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hIf : M.indep I ∧ f ∈ I
            · have h2 : (∑ e : Fin (m + 1),
                  if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then descFact (m + 1 - I.card) (r + 1) else 0) =
                ((I.erase f).card : ℝ) * descFact (m + 1 - I.card) (r + 1) := by
                have : (∑ e : Fin (m + 1),
                    if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then descFact (m + 1 - I.card) (r + 1) else 0) =
                    ∑ e ∈ I.erase f, descFact (m + 1 - I.card) (r + 1) := by
                  rw [← Finset.sum_filter]
                  congr 1
                  ext e
                  simp [hIf.1, hIf.2, Finset.mem_erase, and_comm]
                rw [this, Finset.sum_const, nsmul_eq_mul]
              rw [h2, ite_pos hIf, Finset.card_erase_of_mem hIf.2]
              have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨f, hIf.2⟩
              rw [Nat.cast_sub hpos]; push_cast; rfl
            · rw [ite_neg hIf]
              refine Finset.sum_eq_zero fun e _ => ?_
              have : ¬ (M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f) := fun h => hIf ⟨h.1, h.2.1⟩
              rw [ite_neg this]
          rw [hsum_e]
          simp only [matroidHess, hf, ↓reduceIte]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hIf : M.indep I ∧ f ∈ I
          · simp only [hIf, and_self, ↓reduceIte]
            rw [descFact_succ (m + 1 - I.card) (r + 1)]
            have hI_le : I.card ≤ m + 1 := le_trans (Finset.card_le_univ I) (by simp)
            have hcast : ((m + 1 - I.card : ℕ) : ℝ) = (m + 1 : ℝ) - (I.card : ℝ) := by
              rw [Nat.cast_sub hI_le]; push_cast; ring
            rw [hcast, hd_cast]
            push_cast; ring
          · simp [hIf]
        · have hzero_e : (∑ e : Fin (m + 1), if he : M.indep {e} then
                if hfe : f ≠ e then matroidHess (M.contract e he) r none (some (unSuccAbove e f hfe)) else 0
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            split_ifs with he hfe
            · rw [(matroidHess_contract_apply M r e he).2 none (some (unSuccAbove e f hfe))]; dsimp only; rw [hpa e f hfe]
              refine Finset.sum_eq_zero fun I _ => ?_
              split_ifs with hI
              · exact (hf (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.2))).elim
              · rfl
            · rfl
            · rfl
          rw [hzero_e]
          simp only [matroidHess, hf, ↓reduceIte, mul_zero, zero_add]
      · -- (some f, none)
        rename_i f
        by_cases hf : M.indep {f}
        · have hsum_e : (∑ e : Fin (m + 1), if he : M.indep {e} then
                if hfe : f ≠ e then matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) none else 0
                else 0) =
              ∑ I : Finset (Fin (m + 1)),
                if M.indep I ∧ f ∈ I then ((I.card : ℝ) - 1) * descFact (m + 1 - I.card) (r + 1) else 0 := by
            have h1 : ∀ e : Fin (m + 1), (if he : M.indep {e} then
                  if hfe : f ≠ e then matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) none else 0
                  else 0) =
                ∑ I : Finset (Fin (m + 1)),
                  if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then descFact (m + 1 - I.card) (r + 1) else 0 := by
              intro e
              by_cases he : M.indep {e}
              · rw [dite_pos he]
                by_cases hfe : f ≠ e
                · rw [dite_pos hfe, (matroidHess_contract_apply M r e he).2 (some (unSuccAbove e f hfe)) none]; dsimp only; rw [hpa e f hfe]
                  refine Finset.sum_congr rfl fun I _ => ?_
                  have hne : e ≠ f := Ne.symm hfe
                  by_cases hc : M.indep I ∧ e ∈ I ∧ f ∈ I
                  · have hc' : M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f := ⟨hc.1, hc.2.2, hc.2.1, hne⟩
                    simp [hc, hc']
                  · have hc' : ¬ (M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f) := fun h => hc ⟨h.1, h.2.2.1, h.2.1⟩
                    simp [hc, hc']
                · rw [dite_neg hfe]
                  have hef : e = f := (not_ne_iff.mp hfe).symm
                  symm; refine Finset.sum_eq_zero fun I _ => by simp [hef]
              · rw [dite_neg he]
                symm
                refine Finset.sum_eq_zero fun I _ => ?_
                split_ifs with hI
                · exact (he (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.2.1))).elim
                · rfl
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hIf : M.indep I ∧ f ∈ I
            · have h2 : (∑ e : Fin (m + 1),
                  if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then descFact (m + 1 - I.card) (r + 1) else 0) =
                ((I.erase f).card : ℝ) * descFact (m + 1 - I.card) (r + 1) := by
                have : (∑ e : Fin (m + 1),
                    if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then descFact (m + 1 - I.card) (r + 1) else 0) =
                    ∑ e ∈ I.erase f, descFact (m + 1 - I.card) (r + 1) := by
                  rw [← Finset.sum_filter]
                  congr 1; ext e; simp [hIf.1, hIf.2, Finset.mem_erase, and_comm]
                rw [this, Finset.sum_const, nsmul_eq_mul]
              rw [h2, ite_pos hIf, Finset.card_erase_of_mem hIf.2]
              have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨f, hIf.2⟩
              rw [Nat.cast_sub hpos]; push_cast; rfl
            · rw [ite_neg hIf]
              refine Finset.sum_eq_zero fun e _ => ?_
              have : ¬ (M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f) := fun h => hIf ⟨h.1, h.2.1⟩
              rw [ite_neg this]
          rw [hsum_e]
          simp only [matroidHess, hf, ↓reduceIte]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hIf : M.indep I ∧ f ∈ I
          · simp only [hIf, and_self, ↓reduceIte]
            rw [descFact_succ (m + 1 - I.card) (r + 1)]
            have hI_le : I.card ≤ m + 1 := le_trans (Finset.card_le_univ I) (by simp)
            have hcast : ((m + 1 - I.card : ℕ) : ℝ) = (m + 1 : ℝ) - (I.card : ℝ) := by
              rw [Nat.cast_sub hI_le]; push_cast; ring
            rw [hcast, hd_cast]
            push_cast; ring
          · simp [hIf]
        · have hzero_e : (∑ e : Fin (m + 1), if he : M.indep {e} then
                if hfe : f ≠ e then matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) none else 0
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            split_ifs with he hfe
            · rw [(matroidHess_contract_apply M r e he).2 (some (unSuccAbove e f hfe)) none]; dsimp only; rw [hpa e f hfe]
              refine Finset.sum_eq_zero fun I _ => ?_
              split_ifs with hI
              · exact (hf (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.2))).elim
              · rfl
            · rfl
            · rfl
          rw [hzero_e]
          simp only [matroidHess, hf, ↓reduceIte, mul_zero, zero_add]
      · -- (some f, some g)
        rename_i f g
        by_cases hfg : f ≠ g
        · have hsum_e : (∑ e : Fin (m + 1), if he : M.indep {e} then
                if hfe : f ≠ e then
                  if hge : g ≠ e then
                    matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) (some (unSuccAbove e g hge))
                  else 0
                else 0
                else 0) =
              ∑ I : Finset (Fin (m + 1)),
                if M.indep I ∧ f ∈ I ∧ g ∈ I then ((I.card : ℝ) - 2) * descFact (m + 1 - I.card) r else 0 := by
            have h1 : ∀ e : Fin (m + 1), (if he : M.indep {e} then
                  if hfe : f ≠ e then
                    if hge : g ≠ e then
                      matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) (some (unSuccAbove e g hge))
                    else 0
                  else 0
                  else 0) =
                ∑ I : Finset (Fin (m + 1)),
                  if M.indep I ∧ f ∈ I ∧ g ∈ I ∧ e ∈ I ∧ e ≠ f ∧ e ≠ g then
                    descFact (m + 1 - I.card) r
                  else 0 := by
              intro e
              by_cases he : M.indep {e}
              · rw [dite_pos he]
                by_cases hfe : f ≠ e
                · rw [dite_pos hfe]
                  by_cases hge : g ≠ e
                  · rw [dite_pos hge, (matroidHess_contract_apply M r e he).2 (some (unSuccAbove e f hfe)) (some (unSuccAbove e g hge))]; dsimp only
                    have hpne : unSuccAbove e f hfe ≠ unSuccAbove e g hge := by
                      intro hEq
                      have := congrArg e.succAbove hEq
                      rw [hpa e f hfe, hpa e g hge] at this
                      exact hfg this
                    rw [ite_pos hpne, hpa e f hfe, hpa e g hge]
                    refine Finset.sum_congr rfl fun I _ => ?_
                    have h1' : e ≠ f := Ne.symm hfe
                    have h2' : e ≠ g := Ne.symm hge
                    by_cases hc : M.indep I ∧ e ∈ I ∧ f ∈ I ∧ g ∈ I
                    · have hc' : M.indep I ∧ f ∈ I ∧ g ∈ I ∧ e ∈ I ∧ e ≠ f ∧ e ≠ g :=
                        ⟨hc.1, hc.2.2.1, hc.2.2.2, hc.2.1, h1', h2'⟩
                      simp [hc, hc']
                    · have hc' : ¬ (M.indep I ∧ f ∈ I ∧ g ∈ I ∧ e ∈ I ∧ e ≠ f ∧ e ≠ g) :=
                        fun h => hc ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1⟩
                      simp [hc, hc']
                  · rw [dite_neg hge]
                    have heg : e = g := (not_ne_iff.mp hge).symm
                    symm; refine Finset.sum_eq_zero fun I _ => by simp [heg]
                · rw [dite_neg hfe]
                  have hef : e = f := (not_ne_iff.mp hfe).symm
                  symm; refine Finset.sum_eq_zero fun I _ => by simp [hef]
              · rw [dite_neg he]
                symm
                refine Finset.sum_eq_zero fun I _ => ?_
                split_ifs with hI
                · exact (he (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.2.2.1))).elim
                · rfl
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hIfg : M.indep I ∧ f ∈ I ∧ g ∈ I
            · have h2 : (∑ e : Fin (m + 1),
                  if M.indep I ∧ f ∈ I ∧ g ∈ I ∧ e ∈ I ∧ e ≠ f ∧ e ≠ g then
                    descFact (m + 1 - I.card) r
                  else 0) =
                (((I.erase f).erase g).card : ℝ) * descFact (m + 1 - I.card) r := by
                have : (∑ e : Fin (m + 1),
                    if M.indep I ∧ f ∈ I ∧ g ∈ I ∧ e ∈ I ∧ e ≠ f ∧ e ≠ g then
                      descFact (m + 1 - I.card) r
                    else 0) =
                    ∑ e ∈ (I.erase f).erase g, descFact (m + 1 - I.card) r := by
                  rw [← Finset.sum_filter]
                  congr 1; ext e
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                    hIfg.1, hIfg.2.1, hIfg.2.2]
                  tauto
                rw [this, Finset.sum_const, nsmul_eq_mul]
              rw [h2, ite_pos hIfg]
              have hg_in : g ∈ I.erase f := Finset.mem_erase.mpr ⟨Ne.symm hfg, hIfg.2.2⟩
              rw [Finset.card_erase_of_mem hg_in, Finset.card_erase_of_mem hIfg.2.1]
              have hge2 : 2 ≤ I.card := by
                have hsub : ({f, g} : Finset (Fin (m + 1))) ⊆ I := by
                  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                  · exact hIfg.2.1
                  · rw [Finset.mem_singleton.mp hz]; exact hIfg.2.2
                have := Finset.card_le_card hsub
                rwa [Finset.card_pair hfg] at this
              have : I.card - 1 - 1 = I.card - 2 := by omega
              rw [this, Nat.cast_sub hge2]; push_cast; rfl
            · rw [ite_neg hIfg]
              refine Finset.sum_eq_zero fun e _ => ?_
              have : ¬ (M.indep I ∧ f ∈ I ∧ g ∈ I ∧ e ∈ I ∧ e ≠ f ∧ e ≠ g) :=
                fun h => hIfg ⟨h.1, h.2.1, h.2.2.1⟩
              rw [ite_neg this]
          rw [hsum_e]
          simp only [matroidHess, ite_pos hfg]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hIfg : M.indep I ∧ f ∈ I ∧ g ∈ I
          · simp only [hIfg, and_self, ↓reduceIte]
            rw [descFact_succ (m + 1 - I.card) r]
            have hI_le : I.card ≤ m + 1 := le_trans (Finset.card_le_univ I) (by simp)
            have hcast : ((m + 1 - I.card : ℕ) : ℝ) = (m + 1 : ℝ) - (I.card : ℝ) := by
              rw [Nat.cast_sub hI_le]; push_cast; ring
            rw [hcast, hd_cast]
            ring
          · simp [hIfg]
        · have hEq : f = g := not_ne_iff.mp hfg
          subst hEq
          have hzero_e : (∑ e : Fin (m + 1), if he : M.indep {e} then
                if hfe : f ≠ e then
                  if hge : f ≠ e then
                    matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) (some (unSuccAbove e f hge))
                  else 0
                else 0
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            split_ifs with he hfe
            · simp [matroidHess]
            · rfl
            · rfl
          rw [hzero_e]
          simp only [matroidHess, hfg, ↓reduceIte, mul_zero, zero_add]
    -- Now multiply hcoeff i j by x i * x j and sum over i, j!
    unfold quadForm
    rw [Finset.mul_sum]
    have hlhs : (∑ i, ((m + 1 - r - 2 : ℕ) : ℝ) * ∑ j, x i * matroidHess M r i j * x j) =
        ∑ i, ∑ j, x i * (((m + 1 - r - 2 : ℕ) : ℝ) * matroidHess M r i j) * x j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlhs]
    simp_rw [hcoeff]
    have hsplit : ∀ i j,
        x i * (matroidHess M (r + 1) i j +
          ∑ e : Fin (m + 1), if he : M.indep {e} then
            match i, j with
            | none, none => matroidHess (M.contract e he) r none none
            | none, some f => if hfe : f ≠ e then matroidHess (M.contract e he) r none (some (unSuccAbove e f hfe)) else 0
            | some f, none => if hfe : f ≠ e then matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) none else 0
            | some f, some g => if hfe : f ≠ e then if hge : g ≠ e then
                matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) (some (unSuccAbove e g hge)) else 0 else 0
          else 0) * x j =
        x i * matroidHess M (r + 1) i j * x j +
          ∑ e : Fin (m + 1), if he : M.indep {e} then
            x i * (match i, j with
              | none, none => matroidHess (M.contract e he) r none none
              | none, some f => if hfe : f ≠ e then matroidHess (M.contract e he) r none (some (unSuccAbove e f hfe)) else 0
              | some f, none => if hfe : f ≠ e then matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) none else 0
              | some f, some g => if hfe : f ≠ e then if hge : g ≠ e then
                  matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) (some (unSuccAbove e g hge)) else 0 else 0) * x j
          else 0 := by
      intro i j
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    refine congrArg (_ + ·) ?_
    have hswap : (∑ i : Option (Fin (m + 1)), ∑ e : Fin (m + 1), ∑ j : Option (Fin (m + 1)),
          if he : M.indep {e} then
            x i * (match i, j with
              | none, none => matroidHess (M.contract e he) r none none
              | none, some f => if hfe : f ≠ e then matroidHess (M.contract e he) r none (some (unSuccAbove e f hfe)) else 0
              | some f, none => if hfe : f ≠ e then matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) none else 0
              | some f, some g => if hfe : f ≠ e then if hge : g ≠ e then
                  matroidHess (M.contract e he) r (some (unSuccAbove e f hfe)) (some (unSuccAbove e g hge)) else 0 else 0) * x j
          else 0) =
        ∑ e : Fin (m + 1), if he : M.indep {e} then
          ∑ i : Option (Fin m), ∑ j : Option (Fin m),
            restrictVec e x i * matroidHess (M.contract e he) r i j * restrictVec e x j
        else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : M.indep {e}
      · simp only [dite_pos he]
        -- Bijection Option (Fin m) ≃ {i : Option (Fin (m+1)) // i ≠ some e}
        let emb : Option (Fin m) → Option (Fin (m + 1)) := fun
          | none => none
          | some u => some (e.succAbove u)
        have hemb_inj : Function.Injective emb := by
          intro a b hab
          cases a <;> cases b <;> simp [emb] at hab ⊢
          exact hab
        have hsum_opt : ∀ (F : Option (Fin (m + 1)) → ℝ), F (some e) = 0 →
            (∑ i : Option (Fin (m + 1)), F i) = ∑ i : Option (Fin m), F (emb i) := by
          intro F hFe
          symm
          refine Finset.sum_bij_ne_zero (fun i _ _ => emb i) (fun _ _ _ => Finset.mem_univ _)
            (fun _ _ _ _ _ _ h => hemb_inj h) ?_ (fun _ _ _ => rfl)
          intro i _ hi
          cases i with
          | none => exact ⟨none, Finset.mem_univ _, hi, rfl⟩
          | some f =>
            have hfe : f ≠ e := fun h => hi (h ▸ hFe)
            obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hfe
            exact ⟨some u, Finset.mem_univ _, hi, rfl⟩
        rw [hsum_opt _ (by refine Finset.sum_eq_zero fun j _ => ?_; cases j <;> simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsum_opt _ (by cases i <;> simp [emb])]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases i with _ | u <;> rcases j with _ | v
        · simp [emb, restrictVec]
        · have hne : e.succAbove v ≠ e := Fin.succAbove_ne e v
          simp [emb, restrictVec, hne, unSuccAbove_succAbove]
        · have hne : e.succAbove u ≠ e := Fin.succAbove_ne e u
          simp [emb, restrictVec, hne, unSuccAbove_succAbove]
        · have hne1 : e.succAbove u ≠ e := Fin.succAbove_ne e u
          have hne2 : e.succAbove v ≠ e := Fin.succAbove_ne e v
          simp [emb, restrictVec, hne1, hne2, unSuccAbove_succAbove]
      · simp only [dite_neg he, Finset.sum_const_zero]
    rw [← hswap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]

/-- Euler identity 2 (row-vector relation for `∂₀`):
`bilinForm (matroidHess M (r+1)) 1 x = (n - r - 2) * ∑ j, matroidHess M r none j * x j`. -/
private lemma euler_bilin_zero {n : ℕ} (M : FinMatroid n) (r : ℕ) (hd : 3 ≤ n - r)
    (x : Option (Fin n) → ℝ) :
    bilinForm (matroidHess M (r + 1)) (fun _ => 1) x =
      ((n - r - 2 : ℕ) : ℝ) * ∑ j, matroidHess M r none j * x j := by
  classical
  have hd_cast : ((n - r - 2 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - 2 := by
    have : r + 2 ≤ n := by omega
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  unfold bilinForm
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow : (∑ i, matroidHess M (r + 1) i j) = ((n - r - 2 : ℕ) : ℝ) * matroidHess M r none j := by
    rw [Fintype.sum_option]
    cases j with
    | none =>
      simp only [matroidHess, valAtOne]
      have hsum_e : (∑ e : Fin n, if M.indep {e} then
            ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then descFact (n - I.card) (r + 2) else 0
            else 0) =
          ∑ I : Finset (Fin n), if M.indep I then (I.card : ℝ) * descFact (n - I.card) (r + 2) else 0 := by
        have h1 : ∀ e : Fin n, (if M.indep {e} then
              ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then descFact (n - I.card) (r + 2) else 0
              else 0) =
            ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then descFact (n - I.card) (r + 2) else 0 := by
          intro e; split_ifs with he
          · rfl
          · symm; refine Finset.sum_eq_zero fun I _ => ?_
            split_ifs with hI
            · exact (he (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2))).elim
            · rfl
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hI : M.indep I
        · simp only [hI, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        · simp [hI]
      rw [hsum_e, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hI : M.indep I
      · simp only [hI, ↓reduceIte]
        have h3 : r + 1 + 2 = r + 2 + 1 := by omega
        rw [h3, descFact_succ (n - I.card) (r + 2)]
        have hI_le : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
        have hcast : ((n - I.card : ℕ) : ℝ) = (n : ℝ) - (I.card : ℝ) := by
          exact Nat.cast_sub hI_le
        rw [hcast, hd_cast]; push_cast; ring
      · simp [hI]
    | some f =>
      simp only [matroidHess]
      by_cases hf : M.indep {f}
      · rw [ite_pos hf, ite_pos hf, Finset.mul_sum]
        have hsum_e : (∑ e : Fin n, if e ≠ f then
              ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I ∧ f ∈ I then descFact (n - I.card) (r + 1) else 0
              else 0) =
            ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I then
              ((I.card : ℝ) - 1) * descFact (n - I.card) (r + 1) else 0 := by
          have h1 : ∀ e : Fin n, (if e ≠ f then
                ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I ∧ f ∈ I then descFact (n - I.card) (r + 1) else 0
                else 0) =
              ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then
                descFact (n - I.card) (r + 1) else 0 := by
            intro e; split_ifs with hef
            · refine Finset.sum_congr rfl fun I _ => ?_
              by_cases hc : M.indep I ∧ e ∈ I ∧ f ∈ I
              · have hc' : M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f := ⟨hc.1, hc.2.2, hc.2.1, hef⟩
                simp [hc, hc']
              · have hc' : ¬ (M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f) := fun h => hc ⟨h.1, h.2.2.1, h.2.1⟩
                simp [hc, hc']
            · have hEq : e = f := not_ne_iff.mp hef
              symm; refine Finset.sum_eq_zero fun I _ => by simp [hEq]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hIf : M.indep I ∧ f ∈ I
          · have h2 : (∑ e : Fin n, if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then
                descFact (n - I.card) (r + 1) else 0) =
                ((I.erase f).card : ℝ) * descFact (n - I.card) (r + 1) := by
              have : (∑ e : Fin n, if M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f then
                  descFact (n - I.card) (r + 1) else 0) =
                  ∑ e ∈ I.erase f, descFact (n - I.card) (r + 1) := by
                rw [← Finset.sum_filter]; congr 1; ext e
                simp [hIf.1, hIf.2, Finset.mem_erase, and_comm]
              rw [this, Finset.sum_const, nsmul_eq_mul]
            rw [h2, ite_pos hIf, Finset.card_erase_of_mem hIf.2]
            have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨f, hIf.2⟩
            push_cast [hpos]; rfl
          · rw [ite_neg hIf]
            refine Finset.sum_eq_zero fun e _ => ?_
            have : ¬ (M.indep I ∧ f ∈ I ∧ e ∈ I ∧ e ≠ f) := fun h => hIf ⟨h.1, h.2.1⟩
            rw [ite_neg this]
        rw [hsum_e, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hIf : M.indep I ∧ f ∈ I
        · simp only [hIf, and_self, ↓reduceIte]
          rw [descFact_succ (n - I.card) (r + 1)]
          have hI_le : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
          have hcast : ((n - I.card : ℕ) : ℝ) = (n : ℝ) - (I.card : ℝ) := by
            exact Nat.cast_sub hI_le
          rw [hcast, hd_cast]; push_cast; ring
        · simp [hIf]
      · rw [ite_neg hf, ite_neg hf, zero_add, mul_zero]
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with hef
        · refine Finset.sum_eq_zero fun I _ => ?_
          split_ifs with hI
          · exact (hf (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.2))).elim
          · rfl
        · rfl
  calc (∑ i, 1 * matroidHess M (r + 1) i j * x j)
      = (∑ i, matroidHess M (r + 1) i j) * x j := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = ((n - r - 2 : ℕ) : ℝ) * (matroidHess M r none j * x j) := by rw [hrow]; ring

/-- Euler identity 3 (row-vector relation for `∂_e`, `e` non-loop):
`bilinForm (matroidHess (M.contract e he) r) 1 (restrictVec e x) = (n + 1 - r - 2) * ∑ j, matroidHess M r (some e) j * x j`. -/
private lemma euler_bilin_contract {n : ℕ} (M : FinMatroid (n + 1)) (r : ℕ) (hd : 3 ≤ n + 1 - r)
    (e : Fin (n + 1)) (he : M.indep {e}) (x : Option (Fin (n + 1)) → ℝ) :
    bilinForm (matroidHess (M.contract e he) r) (fun _ => 1) (restrictVec e x) =
      ((n + 1 - r - 2 : ℕ) : ℝ) * ∑ j, matroidHess M r (some e) j * x j := by
  classical
  have hd_cast : ((n + 1 - r - 2 : ℕ) : ℝ) = (n + 1 : ℝ) - (r : ℝ) - 2 := by
    have : r + 2 ≤ n + 1 := by omega
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  unfold bilinForm
  rw [Finset.sum_comm]
  conv_lhs => rw [Fintype.sum_option]
  conv_rhs => rw [Fintype.sum_option]
  -- Split off j = some e on RHS (where matroidHess M r (some e) (some e) = 0)
  have hdiag0 : matroidHess M r (some e) (some e) = 0 := by simp [matroidHess]
  have hsum_f : (∑ f : Fin (n + 1), matroidHess M r (some e) (some f) * x (some f)) =
      ∑ u : Fin n, matroidHess M r (some e) (some (e.succAbove u)) * x (some (e.succAbove u)) := by
    symm
    refine Finset.sum_bij_ne_zero (fun u _ _ => e.succAbove u) (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => Fin.succAbove_right_injective h) ?_ (fun _ _ _ => rfl)
    intro f _ hf
    have hfe : f ≠ e := fun h => hf (by rw [h, hdiag0, zero_mul])
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hfe
    exact ⟨u, Finset.mem_univ _, hf, rfl⟩
  rw [mul_add, hsum_f, Finset.mul_sum]
  congr 1
  · -- j = none
    have hrow : (∑ i : Option (Fin n), matroidHess (M.contract e he) r i none) =
        ((n + 1 - r - 2 : ℕ) : ℝ) * matroidHess M r (some e) none := by
      rw [Fintype.sum_option, (matroidHess_contract_apply M r e he).2 none none]
      have hsum_u : (∑ u : Fin n, matroidHess (M.contract e he) r (some u) none) =
          ∑ I : Finset (Fin (n + 1)), if M.indep I ∧ e ∈ I then
            ((I.card : ℝ) - 1) * descFact (n + 1 - I.card) (r + 1) else 0 := by
        have h1 : ∀ u : Fin n, matroidHess (M.contract e he) r (some u) none =
            ∑ I : Finset (Fin (n + 1)), if M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I then
              descFact (n + 1 - I.card) (r + 1) else 0 :=
          fun u => (matroidHess_contract_apply M r e he).2 (some u) none
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hIe : M.indep I ∧ e ∈ I
        · have h2 : (∑ u : Fin n, if M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I then
              descFact (n + 1 - I.card) (r + 1) else 0) =
              ((I.erase e).card : ℝ) * descFact (n + 1 - I.card) (r + 1) := by
            have hbij : (∑ u : Fin n, if M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I then
                descFact (n + 1 - I.card) (r + 1) else 0) =
                ∑ f ∈ I.erase e, descFact (n + 1 - I.card) (r + 1) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun u _ => e.succAbove u) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne e u, hu.2.2⟩
              · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
              · intro f hf
                obtain ⟨hfe, hfI⟩ := Finset.mem_erase.mp hf
                obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hfe
                exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIe.1, hIe.2, hfI⟩, rfl⟩
            rw [hbij, Finset.sum_const, nsmul_eq_mul]
          rw [h2, ite_pos hIe, Finset.card_erase_of_mem hIe.2]
          have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨e, hIe.2⟩
          push_cast [hpos]; rfl
        · rw [ite_neg hIe]
          refine Finset.sum_eq_zero fun u _ => ?_
          have : ¬ (M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I) := fun h => hIe ⟨h.1, h.2.1⟩
          rw [ite_neg this]
      rw [hsum_u, ← Finset.sum_add_distrib]
      simp only [matroidHess, ite_pos he, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hIe : M.indep I ∧ e ∈ I
      · simp only [hIe, and_self, ↓reduceIte]
        rw [descFact_succ (n + 1 - I.card) (r + 1)]
        have hI_le : I.card ≤ n + 1 := le_trans (Finset.card_le_univ I) (by simp)
        have hcast : ((n + 1 - I.card : ℕ) : ℝ) = (n + 1 : ℝ) - (I.card : ℝ) := by
          rw [Nat.cast_sub hI_le]; push_cast; ring
        rw [hcast, hd_cast]; push_cast; ring
      · simp [hIe]
    calc (∑ i : Option (Fin n), 1 * matroidHess (M.contract e he) r i none * restrictVec e x none)
        = (∑ i : Option (Fin n), matroidHess (M.contract e he) r i none) * x none := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by simp [restrictVec]
      _ = ((n + 1 - r - 2 : ℕ) : ℝ) * (matroidHess M r (some e) none * x none) := by
          rw [hrow]; ring
  · -- j = some u
    refine Finset.sum_congr rfl fun u _ => ?_
    have hne : e ≠ e.succAbove u := Ne.symm (Fin.succAbove_ne e u)
    have hrow : (∑ i : Option (Fin n), matroidHess (M.contract e he) r i (some u)) =
        ((n + 1 - r - 2 : ℕ) : ℝ) * matroidHess M r (some e) (some (e.succAbove u)) := by
      rw [Fintype.sum_option, (matroidHess_contract_apply M r e he).2 none (some u)]
      have hsum_v : (∑ v : Fin n, matroidHess (M.contract e he) r (some v) (some u)) =
          ∑ I : Finset (Fin (n + 1)), if M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I then
            ((I.card : ℝ) - 2) * descFact (n + 1 - I.card) r else 0 := by
        have h1 : ∀ v : Fin n, matroidHess (M.contract e he) r (some v) (some u) =
            ∑ I : Finset (Fin (n + 1)),
              if M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I ∧ e.succAbove v ∈ I ∧ v ≠ u then
                descFact (n + 1 - I.card) r
              else 0 := by
          intro v
          rw [(matroidHess_contract_apply M r e he).2 (some v) (some u)]; dsimp only
          split_ifs with hvu
          · refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hc : M.indep I ∧ e ∈ I ∧ e.succAbove v ∈ I ∧ e.succAbove u ∈ I
            · have hc' : M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I ∧ e.succAbove v ∈ I ∧ v ≠ u :=
                ⟨hc.1, hc.2.1, hc.2.2.2, hc.2.2.1, hvu⟩
              simp [hc, hc']
            · have hc' : ¬ (M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I ∧ e.succAbove v ∈ I ∧ v ≠ u) :=
                fun h => hc ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1⟩
              simp [hc, hc']
          · symm; refine Finset.sum_eq_zero fun I _ => by simp [hvu]
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hIeu : M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I
        · have h2 : (∑ v : Fin n,
              if M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I ∧ e.succAbove v ∈ I ∧ v ≠ u then
                descFact (n + 1 - I.card) r
              else 0) =
              (((I.erase e).erase (e.succAbove u)).card : ℝ) * descFact (n + 1 - I.card) r := by
            have hbij : (∑ v : Fin n,
                if M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I ∧ e.succAbove v ∈ I ∧ v ≠ u then
                  descFact (n + 1 - I.card) r
                else 0) =
                ∑ f ∈ (I.erase e).erase (e.succAbove u), descFact (n + 1 - I.card) r := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun v _ => e.succAbove v) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                refine Finset.mem_erase.mpr ⟨fun h => hv.2.2.2.2 (Fin.succAbove_right_injective h),
                  Finset.mem_erase.mpr ⟨Fin.succAbove_ne e v, hv.2.2.2.1⟩⟩
              · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
              · intro f hf
                obtain ⟨hfu, hf'⟩ := Finset.mem_erase.mp hf
                obtain ⟨hfe, hfI⟩ := Finset.mem_erase.mp hf'
                obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hfe
                have hvu : v ≠ u := fun h => hfu (by rw [h])
                exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIeu.1, hIeu.2.1, hIeu.2.2, hfI, hvu⟩, rfl⟩
            rw [hbij, Finset.sum_const, nsmul_eq_mul]
          rw [h2, ite_pos hIeu]
          have hu_in : e.succAbove u ∈ I.erase e :=
            Finset.mem_erase.mpr ⟨Fin.succAbove_ne e u, hIeu.2.2⟩
          rw [Finset.card_erase_of_mem hu_in, Finset.card_erase_of_mem hIeu.2.1]
          have hge2 : 2 ≤ I.card := by
            have hsub : ({e, e.succAbove u} : Finset (Fin (n + 1))) ⊆ I := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hIeu.2.1
              · rw [Finset.mem_singleton.mp hz]; exact hIeu.2.2
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
          have : I.card - 1 - 1 = I.card - 2 := by omega
          rw [this]; push_cast [hge2]; rfl
        · rw [ite_neg hIeu]
          refine Finset.sum_eq_zero fun v _ => ?_
          have : ¬ (M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I ∧ e.succAbove v ∈ I ∧ v ≠ u) :=
            fun h => hIeu ⟨h.1, h.2.1, h.2.2.1⟩
          rw [ite_neg this]
      rw [hsum_v, ← Finset.sum_add_distrib]
      simp only [matroidHess, ite_pos hne, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hIeu : M.indep I ∧ e ∈ I ∧ e.succAbove u ∈ I
      · simp only [hIeu, and_self, ↓reduceIte]
        rw [descFact_succ (n + 1 - I.card) r]
        have hI_le : I.card ≤ n + 1 := le_trans (Finset.card_le_univ I) (by simp)
        have hcast : ((n + 1 - I.card : ℕ) : ℝ) = (n + 1 : ℝ) - (I.card : ℝ) := by
          rw [Nat.cast_sub hI_le]; push_cast; ring
        rw [hcast, hd_cast]; ring
      · simp [hIeu]
    calc (∑ i : Option (Fin n), 1 * matroidHess (M.contract e he) r i (some u) *
            restrictVec e x (some u))
        = (∑ i : Option (Fin n), matroidHess (M.contract e he) r i (some u)) *
            x (some (e.succAbove u)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by simp [restrictVec]
      _ = ((n + 1 - r - 2 : ℕ) : ℝ) *
            (matroidHess M r (some e) (some (e.succAbove u)) * x (some (e.succAbove u))) := by
          rw [hrow]; ring

/-- Base case `d = 2` (i.e. `r = n - 2`, `n ≥ 2`): `matroidHess M (n - 2)` has at most one
positive eigenvalue, proved directly via parallel-class decomposition + Cauchy–Schwarz. -/
private lemma matroidHess_base_two {n : ℕ} (M : FinMatroid n) (hn : 2 ≤ n) :
    AtMostOnePosEig (matroidHess M (n - 2)) := by
  classical
  let F1 : Finset (Fin n) := Finset.univ.filter (fun e => M.indep {e})
  refine ⟨fun i => match i with
    | none => (n : ℝ)
    | some e => if M.indep {e} then 1 else 0, fun x hx => ?_⟩
  -- Extract the exact entries of matroidHess M (n - 2)
  have h00 : matroidHess M (n - 2) none none = ((Nat.factorial n : ℕ) : ℝ) := by
    simp only [matroidHess, valAtOne]
    have hr : n - 2 + 2 = n := by omega
    rw [hr]
    have hterm : ∀ I : Finset (Fin n),
        (if M.indep I then descFact (n - I.card) n else 0) =
          if I = ∅ then ((Nat.factorial n : ℕ) : ℝ) else 0 := by
      intro I
      by_cases hI : I = ∅
      · subst hI
        simp [M.empty_indep, descFact, Nat.descFactorial_self]
      · have hpos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
        have hlt : ¬ n ≤ n - I.card := by omega
        simp [hI, descFact, hlt]
    simp_rw [hterm]
    simp
  have h0e : ∀ e : Fin n, matroidHess M (n - 2) none (some e) =
      if M.indep {e} then ((Nat.factorial (n - 1) : ℕ) : ℝ) else 0 := by
    intro e
    simp only [matroidHess]
    split_ifs with he
    · have hr : n - 2 + 1 = n - 1 := by omega
      rw [hr]
      have hterm : ∀ I : Finset (Fin n),
          (if M.indep I ∧ e ∈ I then descFact (n - I.card) (n - 1) else 0) =
            if I = {e} then ((Nat.factorial (n - 1) : ℕ) : ℝ) else 0 := by
        intro I
        by_cases hI : I = {e}
        · subst hI
          simp [he, descFact, Nat.descFactorial_self]
        · split_ifs with hc
          · have hgt : 1 < I.card := by
              by_contra hle
              have h1 : I.card = 1 := by
                have := Finset.card_pos.mpr ⟨e, hc.2⟩; omega
              obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
              have : e = y := Finset.mem_singleton.mp hc.2
              exact hI (by rw [this])
            have hlt : ¬ n - 1 ≤ n - I.card := by omega
            simp [descFact, hlt]
          · rfl
      simp_rw [hterm]; simp
    · rfl
  have hef : ∀ e f : Fin n, matroidHess M (n - 2) (some e) (some f) =
      if e ≠ f ∧ M.indep {e, f} then ((Nat.factorial (n - 2) : ℕ) : ℝ) else 0 := by
    intro e f
    simp only [matroidHess]
    by_cases hne : e ≠ f
    · rw [ite_pos hne]
      by_cases hind : M.indep {e, f}
      · rw [ite_pos ⟨hne, hind⟩]
        have hterm : ∀ I : Finset (Fin n),
            (if M.indep I ∧ e ∈ I ∧ f ∈ I then descFact (n - I.card) (n - 2) else 0) =
              if I = {e, f} then ((Nat.factorial (n - 2) : ℕ) : ℝ) else 0 := by
          intro I
          by_cases hI : I = {e, f}
          · subst hI
            simp [hind, Finset.card_pair hne, descFact, Nat.descFactorial_self]
          · split_ifs with hc
            · have hsub : ({e, f} : Finset (Fin n)) ⊆ I := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hc.2.1
                · rw [Finset.mem_singleton.mp hz]; exact hc.2.2
              have hgt : 2 < I.card := by
                have hle := Finset.card_le_card hsub
                rw [Finset.card_pair hne] at hle
                by_contra h2
                have heq : I.card = ({e, f} : Finset (Fin n)).card := by
                  rw [Finset.card_pair hne]; omega
                exact hI (Finset.eq_of_subset_of_card_le hsub (le_of_eq heq)).symm
              have hI_le : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
              have hlt : ¬ n - 2 ≤ n - I.card := by omega
              simp [descFact, hlt]
            · rfl
        simp_rw [hterm]; simp
      · rw [ite_neg (fun h => hind h.2)]
        refine Finset.sum_eq_zero fun I _ => ?_
        split_ifs with hc
        · exfalso; apply hind
          refine M.subset_indep hc.1 ?_
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hc.2.1
          · rw [Finset.mem_singleton.mp hz]; exact hc.2.2
        · rfl
    · rw [ite_neg hne, ite_neg (fun h => hne h.1)]
  -- Factor out (n - 2)! > 0
  set c : ℝ := ((Nat.factorial (n - 2) : ℕ) : ℝ)
  have hc_pos : 0 < c := by positivity
  have hfac1 : ((Nat.factorial (n - 1) : ℕ) : ℝ) = ((n : ℝ) - 1) * c := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    have h2 : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    rw [h2]; push_cast [show 1 ≤ n by omega]; rfl
  have hfac0 : ((Nat.factorial n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * c := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : Nat.factorial n = n * Nat.factorial (n - 1) := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    rw [h2]; push_cast; rw [hfac1]; ring
  -- Define S = ∑_{e ∈ F1} x (some e). From hx, n * x none + S = 0.
  set S : ℝ := ∑ e ∈ F1, x (some e)
  have hnx : (n : ℝ) * x none + S = 0 := by
    rw [Fintype.sum_option] at hx
    have hS : (∑ e : Fin n, (if M.indep {e} then (1 : ℝ) else 0) * x (some e)) = S := by
      dsimp only [S, F1]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    linarith
  -- Compute the quadratic form
  have hQ : (∑ i, ∑ j, x i * matroidHess M (n - 2) i j * x j) =
      c * ((n : ℝ) * ((n : ℝ) - 1) * (x none) ^ 2 + 2 * ((n : ℝ) - 1) * x none * S +
        ∑ e ∈ F1, ∑ f ∈ F1, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0) := by
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option]
    rw [h00, hfac0]
    have h0_sum : (∑ e : Fin n, x none * matroidHess M (n - 2) none (some e) * x (some e)) =
        c * (((n : ℝ) - 1) * x none * S) := by
      simp_rw [h0e, hfac1]
      dsimp only [S, F1]
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    have he_sum : (∑ e : Fin n, x (some e) * matroidHess M (n - 2) (some e) none * x none) =
        c * (((n : ℝ) - 1) * x none * S) := by
      have hsym : ∀ e : Fin n, matroidHess M (n - 2) (some e) none =
          matroidHess M (n - 2) none (some e) := fun e => matroidHess_symm M (n - 2) (some e) none
      simp_rw [hsym, h0e, hfac1]
      dsimp only [S, F1]
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    have hef_sum : (∑ e : Fin n, ∑ f : Fin n, x (some e) * matroidHess M (n - 2) (some e) (some f) * x (some f)) =
        c * ∑ e ∈ F1, ∑ f ∈ F1, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0 := by
      simp_rw [hef]
      have hterm_eq : ∀ e f : Fin n,
          x (some e) * (if e ≠ f ∧ M.indep {e, f} then c else 0) * x (some f) =
          c * (if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0) := by
        intro e f; split_ifs <;> ring
      simp_rw [hterm_eq, ← Finset.mul_sum]
      congr 1
      calc (∑ e : Fin n, ∑ f : Fin n, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0)
          = ∑ e ∈ F1, ∑ f : Fin n, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ F1) fun e _ he => ?_
            have hnot : ¬ M.indep {e} := by simpa [F1] using he
            refine Finset.sum_eq_zero fun f _ => ?_
            have hnot2 : ¬ (e ≠ f ∧ M.indep {e, f}) := fun h =>
              hnot (M.subset_indep h.2 (by simp))
            simp [hnot2]
        _ = ∑ e ∈ F1, ∑ f ∈ F1, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ F1) fun f _ hf => ?_
            have hnot : ¬ M.indep {f} := by simpa [F1] using hf
            have hnot2 : ¬ (e ≠ f ∧ M.indep {e, f}) := fun h =>
              hnot (M.subset_indep h.2 (by simp))
            simp [hnot2]
    rw [Finset.sum_add_distrib, h0_sum, he_sum, hef_sum]
    ring
  -- Wait: hinner above used `Finset.sum_subset` where LHS and RHS had different expressions (`x e * (if ... then c else 0) * x f` vs `c * (if ... then x e * x f else 0)`), which will fail unless we unify them first!
  -- Let's prove the parallel-class inequality cleanly:
  -- Using parallel classes of F1: let P(e) = F1.filter (fun f => ¬ (e ≠ f ∧ M.indep {e, f})).
  -- By parallel_trans, P(e) partitions F1 into equivalence classes!
  -- For each e ∈ F1, let classSum e = ∑ f ∈ P(e), x (some f).
  -- Then ∑_{e ∈ F1} ∑_{f ∈ F1} [indep {e,f}] x_e x_f = S² - ∑_{e ∈ F1} x_e * classSum e
  -- and ∑_{e ∈ F1} x_e * classSum e = ∑_{C ∈ classes} (∑_{e ∈ C} x_e)² ≥ S² / |classes| ≥ S² / n!
  let parClass : Fin n → Finset (Fin n) := fun e => F1.filter (fun f => ¬ (e ≠ f ∧ M.indep {e, f}))
  have hpar_mem : ∀ e ∈ F1, e ∈ parClass e := fun e he =>
    Finset.mem_filter.mpr ⟨he, fun h => h.1 rfl⟩
  have hpar_eq : ∀ e ∈ F1, ∀ f ∈ parClass e, parClass f = parClass e := by
    intro e he f hf
    obtain ⟨hf1, hnef⟩ := Finset.mem_filter.mp hf
    have he_ind : M.indep {e} := (Finset.mem_filter.mp he).2
    have hf_ind : M.indep {f} := (Finset.mem_filter.mp hf1).2
    have hfe : ¬ (f ≠ e ∧ M.indep {f, e}) := fun h =>
      hnef ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩
    ext g
    simp only [parClass, Finset.mem_filter]
    constructor
    · rintro ⟨hg1, hfg⟩
      have hg_ind : M.indep {g} := (Finset.mem_filter.mp hg1).2
      exact ⟨hg1, M.parallel_trans he_ind hf_ind hg_ind hnef hfg⟩
    · rintro ⟨hg1, heg⟩
      have hg_ind : M.indep {g} := (Finset.mem_filter.mp hg1).2
      exact ⟨hg1, M.parallel_trans hf_ind he_ind hg_ind hfe heg⟩
  let classes : Finset (Finset (Fin n)) := F1.image parClass
  have hclasses_le : classes.card ≤ n := by
    calc classes.card ≤ F1.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ F1
      _ = n := by simp
  have hS_classes : S = ∑ C ∈ classes, ∑ e ∈ C, x (some e) := by
    dsimp only [S]
    rw [← Finset.sum_fiberwise_of_maps_to (g := parClass) (fun e he => Finset.mem_image_of_mem parClass he)]
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hC
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf1, hEq⟩
      rw [← hEq]; exact hpar_mem f hf1
    · intro hf
      exact ⟨(Finset.mem_filter.mp hf).1, hpar_eq e₀ he₀ f hf⟩
  have hdep_sum : (∑ e ∈ F1, ∑ f ∈ F1, if ¬ (e ≠ f ∧ M.indep {e, f}) then x (some e) * x (some f) else 0) =
      ∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2 := by
    have h1 : ∀ e ∈ F1, (∑ f ∈ F1, if ¬ (e ≠ f ∧ M.indep {e, f}) then x (some e) * x (some f) else 0) =
        x (some e) * ∑ f ∈ parClass e, x (some f) := by
      intro e _
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := parClass) (fun e he => Finset.mem_image_of_mem parClass he)]
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hC
    have hfilt : F1.filter (fun e => parClass e = parClass e₀) = parClass e₀ := by
      ext f; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hf1, hEq⟩; rw [← hEq]; exact hpar_mem f hf1
      · intro hf; exact ⟨(Finset.mem_filter.mp hf).1, hpar_eq e₀ he₀ f hf⟩
    rw [hfilt, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [hpar_eq e₀ he₀ f hf]
  have hind_plus_dep :
      (∑ e ∈ F1, ∑ f ∈ F1, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0) +
      (∑ e ∈ F1, ∑ f ∈ F1, if ¬ (e ≠ f ∧ M.indep {e, f}) then x (some e) * x (some f) else 0) = S ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ e ∈ F1,
        ((∑ f ∈ F1, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0) +
         (∑ f ∈ F1, if ¬ (e ≠ f ∧ M.indep {e, f}) then x (some e) * x (some f) else 0)) =
        ∑ f ∈ F1, x (some e) * x (some f) := by
      intro e _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1]
    dsimp only [S]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
  -- Cauchy-Schwarz: S² ≤ classes.card * ∑ C ∈ classes, (∑ e ∈ C, x e)² ≤ n * ∑ ...
  have hcs : S ^ 2 ≤ (n : ℝ) * ∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2 := by
    rw [hS_classes]
    have h1 : (∑ C ∈ classes, ∑ e ∈ C, x (some e)) ^ 2 ≤
        (classes.card : ℝ) * ∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2 := by
      have h0 : 0 ≤ ∑ C ∈ classes, ∑ D ∈ classes,
          ((∑ e ∈ C, x (some e)) - (∑ e ∈ D, x (some e))) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ C ∈ classes, ∑ D ∈ classes,
            ((∑ e ∈ C, x (some e)) - (∑ e ∈ D, x (some e))) ^ 2) =
          2 * ((classes.card : ℝ) * (∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2) -
            (∑ C ∈ classes, ∑ e ∈ C, x (some e)) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have h2 : (classes.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hclasses_le
    have h3 : 0 ≤ ∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2 :=
      Finset.sum_nonneg fun C _ => sq_nonneg _
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 h3)
  rw [hQ]
  refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Substitute x none = -S / n
  have hx0 : x none = -S / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]; linarith
  rw [hx0]
  have hsum_ind : (∑ e ∈ F1, ∑ f ∈ F1, if e ≠ f ∧ M.indep {e, f} then x (some e) * x (some f) else 0) =
      S ^ 2 - ∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2 := by
    linarith
  rw [hsum_ind]
  have hsimp : (n : ℝ) * ((n : ℝ) - 1) * (-S / (n : ℝ)) ^ 2 +
      2 * ((n : ℝ) - 1) * (-S / (n : ℝ)) * S + (S ^ 2 - ∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2) =
      (S ^ 2 - (n : ℝ) * ∑ C ∈ classes, (∑ e ∈ C, x (some e)) ^ 2) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]; ring
  rw [hsimp]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hn_pos)

/-- Helper: positivity of `valAtOne M k` when `k ≤ n`. -/
private lemma valAtOne_pos {n : ℕ} (M : FinMatroid n) {k : ℕ} (hk : k ≤ n) :
    0 < valAtOne M k := by
  classical
  unfold valAtOne
  refine Finset.sum_pos' (fun I _ => by
    split_ifs
    · unfold descFact; split_ifs <;> positivity
    · exact le_rfl) ⟨∅, Finset.mem_univ _, ?_⟩
  simp only [M.empty_indep, ↓reduceIte, Finset.card_empty, Nat.sub_zero]
  exact descFact_pos hk

/-- Helper: `matroidHess M r none (some e) > 0` for every non-loop `e` when `r + 2 ≤ n`. -/
private lemma matroidHess_zero_e_pos {n : ℕ} (M : FinMatroid n) {r : ℕ} (hr : r + 2 ≤ n)
    {e : Fin n} (he : M.indep {e}) :
    0 < matroidHess M r none (some e) := by
  classical
  simp only [matroidHess, ite_pos he]
  refine Finset.sum_pos' (fun I _ => by
    split_ifs
    · unfold descFact; split_ifs <;> positivity
    · exact le_rfl) ⟨{e}, Finset.mem_univ _, ?_⟩
  simp only [he, Finset.mem_singleton, and_self, ↓reduceIte, Finset.card_singleton]
  exact descFact_pos (by omega)

/-- Main induction on degree `d = n - r ≥ 2`: for every finite matroid `M` on `Fin n` and `r`
with `n - r = d`, `matroidHess M r` has at most one positive eigenvalue. -/
private lemma matroidHess_atMostOnePosEig :
    ∀ d : ℕ, 2 ≤ d → ∀ {n : ℕ} (M : FinMatroid n) (r : ℕ), n - r = d →
      AtMostOnePosEig (matroidHess M r) := by
  intro d hd
  induction d with
  | zero => omega
  | succ d' ih =>
    intro n M r hnr
    by_cases hd2 : d' = 1
    · -- Base case d = 2
      have hr : r = n - 2 := by omega
      subst hr
      exact matroidHess_base_two M (by omega)
    · -- Inductive step d = d' + 1 ≥ 3
      have hd'_ge2 : 2 ≤ d' := by omega
      have hd3 : 3 ≤ n - r := by omega
      classical
      cases n with
      | zero => omega
      | succ m =>
        -- Active set S = {none} ∪ {some e | M.indep {e}}
        let S : Finset (Option (Fin (m + 1))) :=
          Finset.univ.filter fun i => match i with
            | none => true
            | some e => M.indep {e}
        have hInact : ∀ i, i ∉ S → ∀ j, matroidHess M r i j = 0 := by
          intro i hi j
          cases i with
          | none => simp [S] at hi
          | some e =>
            have hne : ¬ M.indep {e} := by simpa [S] using hi
            cases j with
            | none => simp [matroidHess, hne]
            | some f =>
              simp only [matroidHess]
              split_ifs with hef
              · refine Finset.sum_eq_zero fun I _ => ?_
                split_ifs with hI
                · exact (hne (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.1))).elim
                · rfl
              · rfl
        have hRowPos : ∀ i ∈ S, 0 < ∑ j, matroidHess M r i j := by
          intro i hi
          cases i with
          | none =>
            refine Finset.sum_pos' (fun j _ => matroidHess_nonneg M r none j)
              ⟨none, Finset.mem_univ _, ?_⟩
            simp only [matroidHess]
            exact valAtOne_pos M (by omega)
          | some e =>
            have he : M.indep {e} := by simpa [S] using hi
            refine Finset.sum_pos' (fun j _ => matroidHess_nonneg M r (some e) j)
              ⟨none, Finset.mem_univ _, ?_⟩
            rw [matroidHess_symm M r (some e) none]
            exact matroidHess_zero_e_pos M (by omega) he
        have hnoneS : (none : Option (Fin (m + 1))) ∈ S := by simp [S]
        have hStar : ∀ i ∈ S, i ≠ none → 0 < matroidHess M r none i := by
          intro i hi hne
          cases i with
          | none => exact (hne rfl).elim
          | some e =>
            have he : M.indep {e} := by simpa [S] using hi
            exact matroidHess_zero_e_pos M (by omega) he
        -- Spectral gap inequality from IH + reversed Cauchy-Schwarz + Euler identities!
        have hGap : ∀ x : Option (Fin (m + 1)) → ℝ,
            quadForm (matroidHess M r) x ≤
              ∑ i ∈ S, (∑ j, matroidHess M r i j * x j) ^ 2 / (∑ j, matroidHess M r i j) := by
          intro x
          set k : ℝ := ((m + 1 - r - 2 : ℕ) : ℝ)
          have hk_pos : 0 < k := by
            have : 0 < m + 1 - r - 2 := by omega
            dsimp only [k]
            exact_mod_cast this
          have heuler := euler_quad_identity M r hd3 x
          -- Apply rev_cauchy_schwarz to matroidHess M (r+1)
          have h0_eig : AtMostOnePosEig (matroidHess M (r + 1)) := ih hd'_ge2 M (r + 1) (by omega)
          have h0_q1 : quadForm (matroidHess M (r + 1)) (fun _ => 1) =
              k * ∑ j, matroidHess M r none j := by
            have h := euler_bilin_zero M r hd3 (fun _ => 1)
            simpa [quadForm, bilinForm, k] using h
          have h0_pos : 0 < quadForm (matroidHess M (r + 1)) (fun _ => 1) := by
            rw [h0_q1]; exact mul_pos hk_pos (hRowPos none hnoneS)
          have hcs0 := rev_cauchy_schwarz (matroidHess_symm M (r + 1)) h0_eig h0_pos x
          have h0_bound : quadForm (matroidHess M (r + 1)) x ≤
              k * ((∑ j, matroidHess M r none j * x j) ^ 2 / (∑ j, matroidHess M r none j)) := by
            rw [euler_bilin_zero M r hd3 x, h0_q1] at hcs0
            have hr0 : 0 < ∑ j, matroidHess M r none j := hRowPos none hnoneS
            rw [mul_div_assoc', le_div_iff₀ hr0]
            have hmul : k * (∑ j, matroidHess M r none j) * quadForm (matroidHess M (r + 1)) x ≤
                (k * ∑ j, matroidHess M r none j * x j) ^ 2 := hcs0
            nlinarith
          -- Apply rev_cauchy_schwarz to each contracted matroidHess (M.contract e he) r
          have he_bound : ∀ e : Fin (m + 1),
              (if he : M.indep {e} then
                quadForm (matroidHess (M.contract e he) r) (restrictVec e x) else 0) ≤
              if M.indep {e} then
                k * ((∑ j, matroidHess M r (some e) j * x j) ^ 2 / (∑ j, matroidHess M r (some e) j))
              else 0 := by
            intro e
            by_cases he : M.indep {e}
            · rw [dite_pos he, ite_pos he]
              have he_eig : AtMostOnePosEig (matroidHess (M.contract e he) r) :=
                ih hd'_ge2 (M.contract e he) r (by omega)
              have he_q1 : quadForm (matroidHess (M.contract e he) r) (fun _ => 1) =
                  k * ∑ j, matroidHess M r (some e) j := by
                have h := euler_bilin_contract M r hd3 e he (fun _ => 1)
                have hres : restrictVec e (fun _ => (1 : ℝ)) = fun _ => 1 := by
                  ext i; cases i <;> rfl
                rw [hres] at h
                simpa [quadForm, bilinForm, k] using h
              have heS : some e ∈ S := by simp [S, he]
              have hre : 0 < ∑ j, matroidHess M r (some e) j := hRowPos (some e) heS
              have he_pos : 0 < quadForm (matroidHess (M.contract e he) r) (fun _ => 1) := by
                rw [he_q1]; exact mul_pos hk_pos hre
              have hcse := rev_cauchy_schwarz (matroidHess_symm (M.contract e he) r) he_eig
                he_pos (restrictVec e x)
              rw [euler_bilin_contract M r hd3 e he x, he_q1] at hcse
              rw [mul_div_assoc', le_div_iff₀ hre]
              nlinarith
            · rw [dite_neg he, ite_neg he]
          have hsum_le : quadForm (matroidHess M (r + 1)) x +
              (∑ e : Fin (m + 1), if he : M.indep {e} then
                quadForm (matroidHess (M.contract e he) r) (restrictVec e x) else 0) ≤
              k * ∑ i ∈ S, (∑ j, matroidHess M r i j * x j) ^ 2 / (∑ j, matroidHess M r i j) := by
            have hS_split : (∑ i ∈ S, (∑ j, matroidHess M r i j * x j) ^ 2 / (∑ j, matroidHess M r i j)) =
                (∑ j, matroidHess M r none j * x j) ^ 2 / (∑ j, matroidHess M r none j) +
                ∑ e : Fin (m + 1), if M.indep {e} then
                  (∑ j, matroidHess M r (some e) j * x j) ^ 2 / (∑ j, matroidHess M r (some e) j)
                else 0 := by
              rw [Finset.sum_filter, Fintype.sum_option]
              simp only [↓reduceIte]
            rw [hS_split, mul_add, Finset.mul_sum]
            refine add_le_add h0_bound ?_
            refine Finset.sum_le_sum fun e _ => ?_
            have := he_bound e
            split_ifs at this ⊢ <;> linarith
          have hcomb : k * quadForm (matroidHess M r) x ≤
              k * ∑ i ∈ S, (∑ j, matroidHess M r i j * x j) ^ 2 / (∑ j, matroidHess M r i j) := by
            calc k * quadForm (matroidHess M r) x
                = quadForm (matroidHess M (r + 1)) x +
                    (∑ e : Fin (m + 1), if he : M.indep {e} then
                      quadForm (matroidHess (M.contract e he) r) (restrictVec e x) else 0) := heuler
              _ ≤ _ := hsum_le
          exact le_of_mul_le_mul_left hcomb hk_pos
        exact active_inductive_step (matroidHess M r) (matroidHess_symm M r)
          (matroidHess_nonneg M r) S hInact hRowPos none hnoneS hStar hGap

/-- Factor-two negative correlation for ANY finite matroid `M` on `Fin n` (`n ≥ 2`). -/
private lemma finMatroid_factor_two {n : ℕ} (M : FinMatroid n) (e f : Fin n) (hef : e ≠ f) :
    by
      classical
      exact ((Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I ∧ f ∈ I).card : ℝ) *
          ((Finset.univ.filter fun I : Finset (Fin n) => M.indep I).card : ℝ) ≤
        2 * (((Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I).card : ℝ) *
          ((Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ f ∈ I).card : ℝ)) := by
  classical
  have hn : 2 ≤ n := by
    have hcard := Finset.card_le_univ ({e, f} : Finset (Fin n))
    rw [Finset.card_pair hef, Fintype.card_fin] at hcard
    exact hcard
  set c0 : ℝ := ((Finset.univ.filter fun I : Finset (Fin n) => M.indep I).card : ℝ)
  set cE : ℝ := ((Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I).card : ℝ)
  set cF : ℝ := ((Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ f ∈ I).card : ℝ)
  set cEF : ℝ := ((Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I ∧ f ∈ I).card : ℝ)
  by_cases hcE0 : cE = 0
  · have hcEF0 : cEF = 0 := by
      have hsub : (Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I ∧ f ∈ I) ⊆
          (Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I) := fun I hI => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢; exact ⟨hI.1, hI.2.1⟩
      have hle : cEF ≤ cE := by dsimp only [cEF, cE]; exact_mod_cast Finset.card_le_card hsub
      have hnn : 0 ≤ cEF := by positivity
      linarith
    rw [hcEF0, zero_mul]; positivity
  by_cases hcF0 : cF = 0
  · have hcEF0 : cEF = 0 := by
      have hsub : (Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I ∧ f ∈ I) ⊆
          (Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ f ∈ I) := fun I hI => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢; exact ⟨hI.1, hI.2.2⟩
      have hle : cEF ≤ cF := by dsimp only [cEF, cF]; exact_mod_cast Finset.card_le_card hsub
      have hnn : 0 ≤ cEF := by positivity
      linarith
    rw [hcEF0, zero_mul]; positivity
  have hcE_pos : 0 < cE := lt_of_le_of_ne (by positivity) (Ne.symm hcE0)
  have hcF_pos : 0 < cF := lt_of_le_of_ne (by positivity) (Ne.symm hcF0)
  have he_ind : M.indep {e} := by
    have hpos : 0 < (Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ e ∈ I).card := by
      dsimp only [cE] at hcE_pos; exact_mod_cast hcE_pos
    obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
    have hI' := (Finset.mem_filter.mp hI).2
    exact M.subset_indep hI'.1 (Finset.singleton_subset_iff.mpr hI'.2)
  have hf_ind : M.indep {f} := by
    have hpos : 0 < (Finset.univ.filter fun I : Finset (Fin n) => M.indep I ∧ f ∈ I).card := by
      dsimp only [cF] at hcF_pos; exact_mod_cast hcF_pos
    obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
    have hI' := (Finset.mem_filter.mp hI).2
    exact M.subset_indep hI'.1 (Finset.singleton_subset_iff.mpr hI'.2)
  -- Get AtMostOnePosEig for A = matroidHess M 0
  have hEig : AtMostOnePosEig (matroidHess M 0) :=
    matroidHess_atMostOnePosEig n hn M 0 (Nat.sub_zero n)
  -- Evaluate entries of A = matroidHess M 0
  have hA_ef : matroidHess M 0 (some e) (some f) = cEF := by
    simp only [matroidHess, ite_pos hef, descFact_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Row sum for some e: ∑ j, A (some e) j = (n - 1) * cE
  have hRow_e : (∑ j, matroidHess M 0 (some e) j) = ((n : ℝ) - 1) * cE := by
    rw [Fintype.sum_option]
    simp only [matroidHess, ite_pos he_ind]
    have h1 : (∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then descFact (n - I.card) 1 else 0) =
        ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then (n : ℝ) - (I.card : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs with hI
      · rw [show (1 : ℕ) = 0 + 1 from rfl, descFact_succ, descFact_zero, one_mul, Nat.cast_zero, sub_zero]
        have hle : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
        exact Nat.cast_sub hle
      · rfl
    have h2 : (∑ g : Fin n, if e ≠ g then
          ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I ∧ g ∈ I then descFact (n - I.card) 0 else 0
          else 0) =
        ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then (I.card : ℝ) - 1 else 0 := by
      simp_rw [descFact_zero]
      have hinner : ∀ g : Fin n, (if e ≠ g then
            ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I ∧ g ∈ I then (1 : ℝ) else 0
            else 0) =
          ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I ∧ g ∈ I ∧ g ≠ e then (1 : ℝ) else 0 := by
        intro g; split_ifs with heg
        · refine Finset.sum_congr rfl fun I _ => ?_
          have hge : g ≠ e := Ne.symm heg
          by_cases hc : M.indep I ∧ e ∈ I ∧ g ∈ I
          · simp [hc, hge]
          · have hc' : ¬ (M.indep I ∧ e ∈ I ∧ g ∈ I ∧ g ≠ e) := fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
            simp [hc, hc']
        · have hEq : g = e := (not_ne_iff.mp heg).symm
          symm; refine Finset.sum_eq_zero fun I _ => by simp [hEq]
      simp_rw [hinner]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hIe : M.indep I ∧ e ∈ I
      · rw [ite_pos hIe]
        have hcard : (∑ g : Fin n, if M.indep I ∧ e ∈ I ∧ g ∈ I ∧ g ≠ e then (1 : ℝ) else 0) =
            ((I.erase e).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext g; simp [hIe.1, hIe.2, Finset.mem_erase, and_comm]
        rw [hcard, Finset.card_erase_of_mem hIe.2]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨e, hIe.2⟩
        rw [Nat.cast_sub hpos]; push_cast; rfl
      · rw [ite_neg hIe]
        refine Finset.sum_eq_zero fun g _ => ?_
        have : ¬ (M.indep I ∧ e ∈ I ∧ g ∈ I ∧ g ≠ e) := fun h => hIe ⟨h.1, h.2.1⟩
        rw [ite_neg this]
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hcomb : (∑ I : Finset (Fin n),
        ((if M.indep I ∧ e ∈ I then (n : ℝ) - (I.card : ℝ) else 0) +
         (if M.indep I ∧ e ∈ I then (I.card : ℝ) - 1 else 0))) =
        ∑ I : Finset (Fin n), if M.indep I ∧ e ∈ I then (n : ℝ) - 1 else 0 := by
      refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
    rw [hcomb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hRow_f : (∑ j, matroidHess M 0 (some f) j) = ((n : ℝ) - 1) * cF := by
    rw [Fintype.sum_option]
    simp only [matroidHess, ite_pos hf_ind]
    have h1 : (∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I then descFact (n - I.card) 1 else 0) =
        ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I then (n : ℝ) - (I.card : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs with hI
      · rw [show (1 : ℕ) = 0 + 1 from rfl, descFact_succ, descFact_zero, one_mul, Nat.cast_zero, sub_zero]
        have hle : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
        exact Nat.cast_sub hle
      · rfl
    have h2 : (∑ g : Fin n, if f ≠ g then
          ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I ∧ g ∈ I then descFact (n - I.card) 0 else 0
          else 0) =
        ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I then (I.card : ℝ) - 1 else 0 := by
      simp_rw [descFact_zero]
      have hinner : ∀ g : Fin n, (if f ≠ g then
            ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I ∧ g ∈ I then (1 : ℝ) else 0
            else 0) =
          ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I ∧ g ∈ I ∧ g ≠ f then (1 : ℝ) else 0 := by
        intro g; split_ifs with hfg
        · refine Finset.sum_congr rfl fun I _ => ?_
          have hgf : g ≠ f := Ne.symm hfg
          by_cases hc : M.indep I ∧ f ∈ I ∧ g ∈ I
          · simp [hc, hgf]
          · have hc' : ¬ (M.indep I ∧ f ∈ I ∧ g ∈ I ∧ g ≠ f) := fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
            simp [hc, hc']
        · have hEq : g = f := (not_ne_iff.mp hfg).symm
          symm; refine Finset.sum_eq_zero fun I _ => by simp [hEq]
      simp_rw [hinner]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hIf : M.indep I ∧ f ∈ I
      · rw [ite_pos hIf]
        have hcard : (∑ g : Fin n, if M.indep I ∧ f ∈ I ∧ g ∈ I ∧ g ≠ f then (1 : ℝ) else 0) =
            ((I.erase f).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext g; simp [hIf.1, hIf.2, Finset.mem_erase, and_comm]
        rw [hcard, Finset.card_erase_of_mem hIf.2]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨f, hIf.2⟩
        rw [Nat.cast_sub hpos]; push_cast; rfl
      · rw [ite_neg hIf]
        refine Finset.sum_eq_zero fun g _ => ?_
        have : ¬ (M.indep I ∧ f ∈ I ∧ g ∈ I ∧ g ≠ f) := fun h => hIf ⟨h.1, h.2.1⟩
        rw [ite_neg this]
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hcomb : (∑ I : Finset (Fin n),
        ((if M.indep I ∧ f ∈ I then (n : ℝ) - (I.card : ℝ) else 0) +
         (if M.indep I ∧ f ∈ I then (I.card : ℝ) - 1 else 0))) =
        ∑ I : Finset (Fin n), if M.indep I ∧ f ∈ I then (n : ℝ) - 1 else 0 := by
      refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
    rw [hcomb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Total sum quadForm (matroidHess M 0) 1 = n * (n - 1) * c0
  have hQ1 : quadForm (matroidHess M 0) (fun _ => 1) = (n : ℝ) * ((n : ℝ) - 1) * c0 := by
    unfold quadForm
    simp only [one_mul, mul_one]
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option]
    -- Row 0 sum: ∑ I, ((n-|I|)(n-|I|-1) + |I|(n-|I|)) = ∑ I, (n-1)(n-|I|)
    have hrow0 : matroidHess M 0 none none + ∑ g : Fin n, matroidHess M 0 none (some g) =
        ∑ I : Finset (Fin n), if M.indep I then ((n : ℝ) - 1) * ((n : ℝ) - (I.card : ℝ)) else 0 := by
      simp only [matroidHess, valAtOne]
      have h1 : (∑ g : Fin n, if M.indep {g} then
            ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then descFact (n - I.card) 1 else 0 else 0) =
          ∑ I : Finset (Fin n), if M.indep I then (I.card : ℝ) * descFact (n - I.card) 1 else 0 := by
        have hinner : ∀ g : Fin n, (if M.indep {g} then
              ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then descFact (n - I.card) 1 else 0 else 0) =
            ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then descFact (n - I.card) 1 else 0 := by
          intro g; split_ifs with hg
          · rfl
          · symm; refine Finset.sum_eq_zero fun I _ => ?_
            split_ifs with hI
            · exact (hg (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2))).elim
            · rfl
        simp_rw [hinner]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hI : M.indep I
        · simp only [hI, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        · simp [hI]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hI : M.indep I
      · simp only [hI, ↓reduceIte]
        rw [show (2 : ℕ) = 1 + 1 from rfl, descFact_succ, show (1 : ℕ) = 0 + 1 from rfl,
            descFact_succ, descFact_zero]
        have hle : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
        have hcast : ((n - I.card : ℕ) : ℝ) = (n : ℝ) - (I.card : ℝ) := Nat.cast_sub hle
        rw [hcast]; norm_num; ring
      · simp [hI]
    -- Rows g: ∑ g, (row sum g) = ∑ g, (n-1) * N_g = ∑ I, (n-1) * |I|
    have hrows : (∑ g : Fin n, (matroidHess M 0 (some g) none +
          ∑ h : Fin n, matroidHess M 0 (some g) (some h))) =
        ∑ I : Finset (Fin n), if M.indep I then ((n : ℝ) - 1) * (I.card : ℝ) else 0 := by
      have hg_row : ∀ g : Fin n,
          matroidHess M 0 (some g) none + ∑ h : Fin n, matroidHess M 0 (some g) (some h) =
          ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then (n : ℝ) - 1 else 0 := by
        intro g
        simp only [matroidHess]
        by_cases hg : M.indep {g}
        · rw [ite_pos hg]
          have h1 : (∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then descFact (n - I.card) 1 else 0) =
              ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then (n : ℝ) - (I.card : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun I _ => ?_
            split_ifs with hI
            · rw [show (1 : ℕ) = 0 + 1 from rfl, descFact_succ, descFact_zero, one_mul, Nat.cast_zero, sub_zero]
              have hle : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
              exact Nat.cast_sub hle
            · rfl
          have h2 : (∑ h : Fin n, if g ≠ h then
                ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I ∧ h ∈ I then descFact (n - I.card) 0 else 0
                else 0) =
              ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then (I.card : ℝ) - 1 else 0 := by
            simp_rw [descFact_zero]
            have hinner : ∀ h : Fin n, (if g ≠ h then
                  ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I ∧ h ∈ I then (1 : ℝ) else 0
                  else 0) =
                ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I ∧ h ∈ I ∧ h ≠ g then (1 : ℝ) else 0 := by
              intro h; split_ifs with hgh
              · refine Finset.sum_congr rfl fun I _ => ?_
                have hhg : h ≠ g := Ne.symm hgh
                by_cases hc : M.indep I ∧ g ∈ I ∧ h ∈ I
                · simp [hc, hhg]
                · have hc' : ¬ (M.indep I ∧ g ∈ I ∧ h ∈ I ∧ h ≠ g) := fun x => hc ⟨x.1, x.2.1, x.2.2.1⟩
                  simp [hc, hc']
              · have hEq : h = g := (not_ne_iff.mp hgh).symm
                symm; refine Finset.sum_eq_zero fun I _ => by simp [hEq]
            simp_rw [hinner]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hIg : M.indep I ∧ g ∈ I
            · rw [ite_pos hIg]
              have hcard : (∑ h : Fin n, if M.indep I ∧ g ∈ I ∧ h ∈ I ∧ h ≠ g then (1 : ℝ) else 0) =
                  ((I.erase g).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext h; simp [hIg.1, hIg.2, Finset.mem_erase, and_comm]
              rw [hcard, Finset.card_erase_of_mem hIg.2]
              have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨g, hIg.2⟩
              rw [Nat.cast_sub hpos]; push_cast; rfl
            · rw [ite_neg hIg]
              refine Finset.sum_eq_zero fun h _ => ?_
              have : ¬ (M.indep I ∧ g ∈ I ∧ h ∈ I ∧ h ≠ g) := fun x => hIg ⟨x.1, x.2.1⟩
              rw [ite_neg this]
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
        · rw [ite_neg hg, zero_add]
          have hzero1 : (∑ h : Fin n, if g ≠ h then
                ∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I ∧ h ∈ I then descFact (n - I.card) 0 else 0
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun h _ => ?_
            split_ifs with hgh
            · refine Finset.sum_eq_zero fun I _ => ?_
              split_ifs with hI
              · exact (hg (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2.1))).elim
              · rfl
            · rfl
          have hzero2 : (∑ I : Finset (Fin n), if M.indep I ∧ g ∈ I then (n : ℝ) - 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun I _ => ?_
            split_ifs with hI
            · exact (hg (M.subset_indep hI.1 (Finset.singleton_subset_iff.mpr hI.2))).elim
            · rfl
          rw [hzero1, hzero2]
      simp_rw [hg_row]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hI : M.indep I
      · simp only [hI, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      · simp [hI]
    rw [hrow0, hrows, ← Finset.sum_add_distrib]
    have hcomb : (∑ I : Finset (Fin n),
        ((if M.indep I then ((n : ℝ) - 1) * ((n : ℝ) - (I.card : ℝ)) else 0) +
         (if M.indep I then ((n : ℝ) - 1) * (I.card : ℝ) else 0))) =
        ∑ I : Finset (Fin n), if M.indep I then (n : ℝ) * ((n : ℝ) - 1) else 0 := by
      refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
    rw [hcomb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc0_pos : 0 < c0 := by
    have : 0 < (Finset.univ.filter fun I : Finset (Fin n) => M.indep I).card :=
      Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.empty_indep⟩⟩
    dsimp only [c0]; exact_mod_cast this
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hQ1_pos : 0 < quadForm (matroidHess M 0) (fun _ => 1) := by
    rw [hQ1]; positivity
  -- Apply rev_cauchy_schwarz to x = cF • δ_{some e} + cE • δ_{some f}
  let x : Option (Fin n) → ℝ := fun i =>
    if i = some e then cF else if i = some f then cE else 0
  have hcs := rev_cauchy_schwarz (matroidHess_symm M 0) hEig hQ1_pos x
  have hQx : quadForm (matroidHess M 0) x = 2 * cE * cF * cEF := by
    unfold quadForm
    have hsupp : ∀ i : Option (Fin n),
        (∑ j, x i * matroidHess M 0 i j * x j) =
          if i = some e then cF * (cF * matroidHess M 0 (some e) (some e) + cE * matroidHess M 0 (some e) (some f))
          else if i = some f then cE * (cF * matroidHess M 0 (some f) (some e) + cE * matroidHess M 0 (some f) (some f))
          else 0 := by
      intro i
      have hinner : ∀ a : Option (Fin n), (∑ j, matroidHess M 0 a j * x j) =
          cF * matroidHess M 0 a (some e) + cE * matroidHess M 0 a (some f) := by
        intro a
        have hsplit : ∀ j, matroidHess M 0 a j * x j =
            (if j = some e then matroidHess M 0 a (some e) * cF else 0) +
            (if j = some f then matroidHess M 0 a (some f) * cE else 0) := by
          intro j
          by_cases hje : j = some e
          · subst hje; have hne' : some e ≠ some f := fun h => hef (Option.some.inj h)
            simp [x, hne']
          · by_cases hjf : j = some f
            · subst hjf; simp [x, hje]
            · simp [x, hje, hjf]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      by_cases hie : i = some e
      · subst hie
        have hsum : (∑ j, x (some e) * matroidHess M 0 (some e) j * x j) =
            cF * ∑ j, matroidHess M 0 (some e) j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [x, ↓reduceIte]; ring
        rw [hsum, hinner, ite_pos rfl]
      · by_cases hif : i = some f
        · subst hif
          have hsum : (∑ j, x (some f) * matroidHess M 0 (some f) j * x j) =
              cE * ∑ j, matroidHess M 0 (some f) j * x j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [x, hie, ↓reduceIte]; ring
          rw [hsum, hinner, ite_neg hie, ite_pos rfl]
        · rw [ite_neg hie, ite_neg hif]
          refine Finset.sum_eq_zero fun j _ => by simp [x, hie, hif]
    simp_rw [hsupp]
    have hsplit2 : ∀ i,
        (if i = some e then cF * (cF * matroidHess M 0 (some e) (some e) + cE * matroidHess M 0 (some e) (some f))
         else if i = some f then cE * (cF * matroidHess M 0 (some f) (some e) + cE * matroidHess M 0 (some f) (some f))
         else 0) =
        (if i = some e then cF * (cF * matroidHess M 0 (some e) (some e) + cE * matroidHess M 0 (some e) (some f)) else 0) +
        (if i = some f then cE * (cF * matroidHess M 0 (some f) (some e) + cE * matroidHess M 0 (some f) (some f)) else 0) := by
      intro i
      by_cases hie : i = some e
      · subst hie; have hne' : some e ≠ some f := fun h => hef (Option.some.inj h); simp [hne']
      · by_cases hif : i = some f
        · subst hif; simp [hie]
        · simp [hie, hif]
    simp only [hsplit2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdee : matroidHess M 0 (some e) (some e) = 0 := by simp [matroidHess]
    have hdff : matroidHess M 0 (some f) (some f) = 0 := by simp [matroidHess]
    rw [hdee, hdff, matroidHess_symm M 0 (some f) (some e), hA_ef]
    ring
  have hB1x : bilinForm (matroidHess M 0) (fun _ => 1) x = 2 * ((n : ℝ) - 1) * cE * cF := by
    unfold bilinForm
    rw [Finset.sum_comm]
    have h1 : ∀ j, (∑ i, 1 * matroidHess M 0 i j * x j) = (∑ i, matroidHess M 0 j i) * x j := by
      intro j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [matroidHess_symm M 0 i j]; ring
    simp_rw [h1]
    have hsplit : ∀ j, (∑ i, matroidHess M 0 j i) * x j =
        (if j = some e then (∑ i, matroidHess M 0 (some e) i) * cF else 0) +
        (if j = some f then (∑ i, matroidHess M 0 (some f) i) * cE else 0) := by
      intro j
      by_cases hje : j = some e
      · subst hje; have hne' : some e ≠ some f := fun h => hef (Option.some.inj h); simp [x, hne']
      · by_cases hjf : j = some f
        · subst hjf; simp [x, hje]
        · simp [x, hje, hjf]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hRow_e, hRow_f]; ring
  rw [hQ1, hQx, hB1x] at hcs
  have hfac_pos : 0 < 2 * ((n : ℝ) - 1) * cE * cF := by positivity
  have hbound : (n : ℝ) * (cEF * c0) ≤ 2 * ((n : ℝ) - 1) * (cE * cF) := by nlinarith
  have hbound2 : (n : ℝ) * (cEF * c0) ≤ (n : ℝ) * (2 * (cE * cF)) := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  nlinarith

/-! ### Part 4: Graphic Matroid of a Finite Simple Graph -/

/-- Number of edges + number of connected components = number of vertices for any finite forest. -/
private lemma card_edgeFinset_add_card_cc_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ k : ℕ, ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
      F.IsAcyclic → F.edgeFinset.card = k →
      k + Fintype.card F.ConnectedComponent = Fintype.card V := by
  intro k
  induction k with
  | zero =>
    intro F _ _ hcard
    have hFbot : F = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hmem : s(u, v) ∈ F.edgeFinset := F.mem_edgeFinset.mpr huv
      have := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
    subst hFbot
    have heq : (⊥ : SimpleGraph V).ConnectedComponent ≃ V :=
      { toFun := ConnectedComponent.lift id (fun u v h _ => by
          cases h with
          | nil => rfl
          | cons hadj _ => exact False.elim (by simp at hadj))
        invFun := (⊥ : SimpleGraph V).connectedComponentMk
        left_inv := ConnectedComponent.ind fun _ => rfl
        right_inv := fun _ => rfl }
    simp [Fintype.card_congr heq]
  | succ k ih =>
    intro F _ hAcyc hcard
    classical
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < F.edgeFinset.card)
    obtain ⟨u, v⟩ := e
    have huv : F.Adj u v := F.mem_edgeFinset.mp he
    let F' : SimpleGraph V := F.deleteEdges {s(u, v)}
    have hF'le : F' ≤ F := deleteEdges_le {s(u, v)}
    have hF'Acyc : F'.IsAcyclic := by
      intro w p hp
      exact hAcyc (p.map (Hom.ofLE hF'le)) (hp.map Function.injective_id)
    have hF'card : F'.edgeFinset.card = k := by
      have hset : F'.edgeFinset = F.edgeFinset.erase s(u, v) := by
        ext x
        simp only [mem_edgeFinset, F', edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
          Finset.mem_erase, and_comm]
      rw [hset, Finset.card_erase_of_mem he, hcard, Nat.add_sub_cancel]
    have hnotReach : ¬ F'.Reachable u v := by
      rintro ⟨p⟩
      let q := p.toPath
      have hq : q.1.IsPath := q.2
      have hq_map : (q.1.map (Hom.ofLE hF'le)).IsPath := hq.map Function.injective_id
      have hnotMem : s(u, v) ∉ (q.1.map (Hom.ofLE hF'le)).edges := by
        intro hm
        have hmem_e := Walk.edges_subset_edgeSet q.1
        rw [Walk.edges_map] at hm
        obtain ⟨x, hx, hEq⟩ := List.mem_map.mp hm
        have hxe : x = s(u, v) := by
          cases x with | h a b => simpa using hEq
        subst hxe
        have := hmem_e hx
        simp [F'] at this
      have hcyc : (Walk.cons huv (q.1.map (Hom.ofLE hF'le)).reverse).IsCycle := by
        rw [Walk.isCycle_def]
        refine ⟨⟨?_⟩, by simp, ?_⟩
        · rw [Walk.edges_cons, List.nodup_cons]
          refine ⟨?_, hq_map.reverse.isTrail.edges_nodup⟩
          rwa [Walk.edges_reverse, List.mem_reverse]
        · simp
      exact hAcyc _ hcyc
    -- Show F'.ConnectedComponent has card = F.ConnectedComponent + 1
    -- Map c' ↦ (if c' = [v]_{F'} then [u]_{F'} else c')? Better: the quotient map φ : CC(F') → CC(F)
    -- is surjective, identifies [u]_{F'} and [v]_{F'}, and is injective everywhere else!
    let φ : F'.ConnectedComponent → F.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hF'le)
    have hφ_surj : Function.Surjective φ := fun c => by
      obtain ⟨w, rfl⟩ := c.exists_rep
      exact ⟨F'.connectedComponentMk w, rfl⟩
    have hne_cc : F'.connectedComponentMk u ≠ F'.connectedComponentMk v := by
      intro h; exact hnotReach (ConnectedComponent.exact h)
    have hφ_uv : φ (F'.connectedComponentMk u) = φ (F'.connectedComponentMk v) :=
      ConnectedComponent.sound huv.reachable
    -- Reachability in F is generated by reachability in F' plus the single edge {u, v}
    have hreach_F : ∀ a b : V, F.Reachable a b →
        F'.Reachable a b ∨ (F'.Reachable a u ∧ F'.Reachable v b) ∨ (F'.Reachable a v ∧ F'.Reachable u b) := by
      rintro a b ⟨p⟩
      induction p with
      | nil => exact Or.inl (Reachable.refl _)
      | @cons a c b hac p' ihp =>
        have hac_or : F'.Adj a c ∨ s(a, c) = s(u, v) := by
          by_cases h : s(a, c) = s(u, v)
          · exact Or.inr h
          · exact Or.inl (by simp [F', hac, h])
        rcases hac_or with hac' | heq
        · rcases ihp with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (hac'.reachable.trans h1)
          · exact Or.inr (Or.inl ⟨hac'.reachable.trans h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hac'.reachable.trans h1, h2⟩)
        · have huv_or : (a = u ∧ c = v) ∨ (a = v ∧ c = u) := Sym2.eq_iff.mp heq
          rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ihp with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨Reachable.refl _, h1⟩)
            · exact (hnotReach h1.symm).elim
            · exact Or.inl h2
          · rcases ihp with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨Reachable.refl _, h1⟩)
            · exact Or.inl h2
            · exact (hnotReach h1).elim
    -- Therefore φ restricted to (Finset.univ.erase [v]_{F'}) is a bijection onto F.ConnectedComponent!
    have hbij : Fintype.card F.ConnectedComponent = Fintype.card F'.ConnectedComponent - 1 := by
      have hcard_eq : (Finset.univ : Finset F.ConnectedComponent).card =
          ((Finset.univ : Finset F'.ConnectedComponent).erase (F'.connectedComponentMk v)).card := by
        symm
        refine Finset.card_bij (fun c _ => φ c) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro c₁ hc₁ c₂ hc₂ hEq
          obtain ⟨a, rfl⟩ := c₁.exists_rep
          obtain ⟨b, rfl⟩ := c₂.exists_rep
          have hnev₁ : F'.connectedComponentMk a ≠ F'.connectedComponentMk v := (Finset.mem_erase.mp hc₁).1
          have hnev₂ : F'.connectedComponentMk b ≠ F'.connectedComponentMk v := (Finset.mem_erase.mp hc₂).1
          have hF : F.Reachable a b := ConnectedComponent.exact hEq
          rcases hreach_F a b hF with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ConnectedComponent.sound h1
          · exact (hnev₂ (ConnectedComponent.sound h2.symm)).elim
          · exact (hnev₁ (ConnectedComponent.sound h1)).elim
        · intro c _
          obtain ⟨c', rfl⟩ := hφ_surj c
          by_cases hc' : c' = F'.connectedComponentMk v
          · subst hc'
            exact ⟨F'.connectedComponentMk u, Finset.mem_erase.mpr ⟨hne_cc, Finset.mem_univ _⟩, hφ_uv⟩
          · exact ⟨c', Finset.mem_erase.mpr ⟨hc', Finset.mem_univ _⟩, rfl⟩
      rw [Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_eq
      exact hcard_eq
    have hpos_cc : 1 ≤ Fintype.card F'.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨F'.connectedComponentMk u⟩
    have hIH := ih F' hF'Acyc hF'card
    omega

/-- Adding an edge between two vertices in different connected components of a forest keeps it
acyclic. -/
private lemma isAcyclic_sup_edge_of_not_reachable {V : Type*} {F : SimpleGraph V}
    (hAcyc : F.IsAcyclic) {u v : V} (huv : u ≠ v) (hnot : ¬ F.Reachable u v) :
    (F ⊔ fromEdgeSet {s(u, v)}).IsAcyclic := by
  intro w p hp
  -- Does p use s(u, v)?
  by_cases hmem : s(u, v) ∈ p.edges
  · -- Extract a walk in F from u to v by deleting the single occurrence of s(u, v) in the cycle p
    classical
    obtain ⟨a, b, hab_eq, q, hq_edges⟩ :
        ∃ (a b : V), s(a, b) = s(u, v) ∧ ∃ (q : (F ⊔ fromEdgeSet {s(u, v)}).Walk b a),
          s(u, v) ∉ q.edges := by
      have htrail : p.IsTrail := hp.isTrail
      have havoid : ∀ {x y : V} (r : (F ⊔ fromEdgeSet {s(u, v)}).Walk x y),
          r.IsTrail → s(u, v) ∈ r.edges →
          ∃ (a b : V), s(a, b) = s(u, v) ∧
            (∃ r₁ : (F ⊔ fromEdgeSet {s(u, v)}).Walk x a, s(u, v) ∉ r₁.edges) ∧
            (∃ r₂ : (F ⊔ fromEdgeSet {s(u, v)}).Walk b y, s(u, v) ∉ r₂.edges) := by
        intro x y r hr hmr
        induction r with
        | nil => simp at hmr
        | @cons x z y hxz r' ihr =>
          have hnd : s(x, z) ∉ r'.edges ∧ r'.IsTrail := by
            have := hr.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at this
            exact ⟨this.1, ⟨this.2⟩⟩
          rw [Walk.edges_cons, List.mem_cons] at hmr
          rcases hmr with heq | hmr'
          · exact ⟨x, z, heq.symm, ⟨Walk.nil, by simp⟩, ⟨r', fun hm => hnd.1 (heq ▸ hm)⟩⟩
          · obtain ⟨a, b, hab, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := ihr hnd.2 hmr'
            have hne_xz : s(x, z) ≠ s(u, v) := fun h => hnd.1 (by rwa [h])
            exact ⟨a, b, hab, ⟨Walk.cons hxz r₁, by simp [hne_xz.symm, hr₁]⟩, ⟨r₂, hr₂⟩⟩
      obtain ⟨a, b, hab, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := havoid p htrail hmem
      let r_ba := r₂.append r₁
      have hr_ba : s(u, v) ∉ r_ba.edges := by
        rw [Walk.edges_append, List.mem_append]; tauto
      exact ⟨a, b, hab, r_ba, hr_ba⟩
    -- Lift q to a walk in F since s(u, v) ∉ q.edges
    have hqF : F.Reachable b a := by
      have hlift : ∀ {x y : V} (r : (F ⊔ fromEdgeSet {s(u, v)}).Walk x y),
          s(u, v) ∉ r.edges → F.Reachable x y := by
        intro x y r hr
        induction r with
        | nil => exact Reachable.refl _
        | @cons x z y hxz r' ihr =>
          rw [Walk.edges_cons, List.mem_cons] at hr
          push Not at hr
          have hFxz : F.Adj x z := by
            rcases hxz with h | h
            · exact h
            · exact (hr.1 h.1.symm).elim
          exact hFxz.reachable.trans (ihr hr.2)
      exact hlift q hq_edges
    rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hqF.symm
    · exact hnot hqF
  · -- p avoids s(u, v), so p lifts to a cycle in F, contradicting hAcyc!
    have hlift_cyc : ∀ {x y : V} (r : (F ⊔ fromEdgeSet {s(u, v)}).Walk x y),
        s(u, v) ∉ r.edges →
        ∃ rF : F.Walk x y, rF.support = r.support ∧ rF.edges = r.edges ∧ rF.length = r.length := by
      intro x y r hr
      induction r with
      | nil => exact ⟨Walk.nil, rfl, rfl, rfl⟩
      | @cons x z y hxz r' ihr =>
        rw [Walk.edges_cons, List.mem_cons] at hr
        push Not at hr
        have hFxz : F.Adj x z := by
          rcases hxz with h | h
          · exact h
          · exact (hr.1 h.1.symm).elim
        obtain ⟨rF', hsup, hedges, hlen⟩ := ihr hr.2
        exact ⟨Walk.cons hFxz rF', by simp [hsup], by simp [hedges], by simp [hlen]⟩
    obtain ⟨pF, hsup, hedges, hlen⟩ := hlift_cyc p hmem
    have hpF_cyc : pF.IsCycle := by
      rw [Walk.isCycle_def] at hp ⊢
      refine ⟨⟨by rw [hedges]; exact hp.1.edges_nodup⟩, ?_, by rw [hsup]; exact hp.2.2⟩
      intro hnil
      subst hnil
      simp only [Walk.length_nil] at hlen
      cases p with
      | nil => exact hp.2.1 rfl
      | cons _ _ => simp at hlen
    exact hAcyc pF hpF_cyc

/-- The graphic matroid of a finite simple graph `G`, indexed by `eEquiv : G.edgeFinset ≃ Fin n`. -/
private noncomputable def graphicMatroid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eEquiv : G.edgeFinset ≃ Fin G.edgeFinset.card) : FinMatroid G.edgeFinset.card where
  indep I := (fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))).IsAcyclic
  empty_indep := by
    have h : fromEdgeSet ((∅ : Finset (Fin G.edgeFinset.card)).image
        (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V)) = ⊥ := by
      simp
    rw [h]
    exact isAcyclic_bot
  subset_indep {I J} hJ hIJ := by
    have hle : fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V)) ≤
        fromEdgeSet (J.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V)) := by
      refine fromEdgeSet_mono ?_
      exact Finset.coe_subset.mpr (Finset.image_subset_image hIJ)
    intro w p hp
    exact hJ (p.map (Hom.ofLE hle)) (hp.map Function.injective_id)
  aug {I J} hI hJ hlt := by
    classical
    let FI : SimpleGraph V := fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))
    let FJ : SimpleGraph V := fromEdgeSet (J.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))
    have hnoDiag : ∀ i : Fin G.edgeFinset.card, ¬ (eEquiv.symm i : Sym2 V).IsDiag :=
      fun i => G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (eEquiv.symm i).2)
    have hcard_edge : ∀ K : Finset (Fin G.edgeFinset.card),
        (fromEdgeSet (K.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))).edgeFinset.card = K.card := by
      intro K
      have hset : (fromEdgeSet (K.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))).edgeFinset =
          K.image (fun i => (eEquiv.symm i : Sym2 V)) := by
        ext x
        simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
        constructor
        · exact fun h => h.1
        · intro hx
          refine ⟨hx, ?_⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hnoDiag i
      rw [hset, Finset.card_image_of_injective]
      intro a b hab
      exact eEquiv.symm.injective (Subtype.ext hab)
    have hccI := card_edgeFinset_add_card_cc_of_isAcyclic I.card FI hI (by convert hcard_edge I)
    have hccJ := card_edgeFinset_add_card_cc_of_isAcyclic J.card FJ hJ (by convert hcard_edge J)
    have hcc_lt : Fintype.card FJ.ConnectedComponent < Fintype.card FI.ConnectedComponent := by omega
    -- There must exist an edge in J whose endpoints are not reachable in FI
    have hex : ∃ x ∈ J, ∀ u v : V, (eEquiv.symm x : Sym2 V) = s(u, v) → ¬ FI.Reachable u v := by
      by_contra hall
      push Not at hall
      have hreach_imp : ∀ u v : V, FJ.Reachable u v → FI.Reachable u v := by
        rintro u v ⟨p⟩
        induction p with
        | nil => exact Reachable.refl _
        | @cons a b c hab p' ihp =>
          have hmem : s(a, b) ∈ J.image (fun i => (eEquiv.symm i : Sym2 V)) := by
            have := hab.1
            simpa using this
          obtain ⟨x, hxJ, hxEq⟩ := Finset.mem_image.mp hmem
          obtain ⟨u, v, huvEq, hFIuv⟩ := hall x hxJ
          have hpair : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := Sym2.eq_iff.mp (hxEq.symm.trans huvEq)
          have hFIab : FI.Reachable a b := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hFIuv
            · exact hFIuv.symm
          exact hFIab.trans ihp
      -- Surjection from FJ.ConnectedComponent to FI.ConnectedComponent
      let ψ : FJ.ConnectedComponent → FI.ConnectedComponent :=
        ConnectedComponent.lift (fun w => FI.connectedComponentMk w)
          (fun a b h _ => ConnectedComponent.sound (hreach_imp a b ⟨h⟩))
      have hψ_surj : Function.Surjective ψ := fun c => by
        obtain ⟨w, rfl⟩ := c.exists_rep
        exact ⟨FJ.connectedComponentMk w, rfl⟩
      have hle := Fintype.card_le_of_surjective ψ hψ_surj
      omega
    obtain ⟨x, hxJ, hxnot⟩ := hex
    obtain ⟨u, v, huvEq⟩ : ∃ u v : V, (eEquiv.symm x : Sym2 V) = s(u, v) := by
      cases h : (eEquiv.symm x : Sym2 V) with
      | h u v => exact ⟨u, v, rfl⟩
    have huv_ne : u ≠ v := by
      intro h; subst h
      have := hnoDiag x
      rw [huvEq] at this
      exact this (Sym2.mk_isDiag_iff.mpr rfl)
    have hnotReach : ¬ FI.Reachable u v := hxnot u v huvEq
    have hxI : x ∉ I := by
      intro hmem
      have hadj : FI.Adj u v := by
        simp only [FI, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨x, hmem, huvEq⟩, huv_ne⟩
      exact hnotReach hadj.reachable
    refine ⟨x, hxJ, hxI, ?_⟩
    have hgraph_eq : fromEdgeSet (((insert x I).image (fun i => (eEquiv.symm i : Sym2 V))) : Set (Sym2 V)) =
        FI ⊔ fromEdgeSet {s(u, v)} := by
      ext a b
      simp only [fromEdgeSet_adj, sup_adj, Finset.image_insert, Finset.coe_insert,
        Set.mem_insert_iff, Set.mem_singleton_iff, huvEq, FI]
      tauto
    rw [hgraph_eq]
    exact isAcyclic_sup_edge_of_not_reachable hI huv_ne hnotReach

end FactorTwoProof

/-- The inequality holds with a factor `2` on the right-hand side [BH20, Propositions 4.21 and
4.25]. -/
theorem uniform_forests_negative_association.variants.factor_two (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    numForests G {e, f} * numForests G ∅ ≤ 2 * (numForests G {e} * numForests G {f}) := by
  classical
  let eEquiv : G.edgeFinset ≃ Fin G.edgeFinset.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)
  let M : FinMatroid G.edgeFinset.card := graphicMatroid G eEquiv
  let ie : Fin G.edgeFinset.card := eEquiv ⟨e, G.mem_edgeFinset.mpr he⟩
  let if' : Fin G.edgeFinset.card := eEquiv ⟨f, G.mem_edgeFinset.mpr hf⟩
  have hief : ie ≠ if' := by
    intro h
    have := eEquiv.injective h
    exact hef (congrArg Subtype.val this)
  have hnoDiag : ∀ i : Fin G.edgeFinset.card, ¬ (eEquiv.symm i : Sym2 V).IsDiag :=
    fun i => G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (eEquiv.symm i).2)
  have hmem_toGraph : ∀ (I : Finset (Fin G.edgeFinset.card)) (x : Sym2 V),
      x ∈ (fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))).edgeSet ↔
      x ∈ I.image (fun i => (eEquiv.symm i : Sym2 V)) := by
    intro I x
    simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hnoDiag i
  -- General bijection between {F ≤ G | F.IsAcyclic ∧ X ⊆ F.edgeSet} and {I | M.indep I ∧ X' ⊆ I}
  have hcount : ∀ (X : Set (Sym2 V)) (X' : Finset (Fin G.edgeFinset.card)),
      (∀ I : Finset (Fin G.edgeFinset.card),
        X ⊆ (fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))).edgeSet ↔
        X' ⊆ I) →
      numForests G X = (Finset.univ.filter fun I : Finset (Fin G.edgeFinset.card) =>
        M.indep I ∧ X' ⊆ I).card := by
    intro X X' hX
    unfold numForests
    let S : Set (SimpleGraph V) := {F : SimpleGraph V | F ≤ G ∧ F.IsAcyclic ∧ X ⊆ F.edgeSet}
    let T : Finset (Finset (Fin G.edgeFinset.card)) :=
      Finset.univ.filter fun I => M.indep I ∧ X' ⊆ I
    have hS_eq : S = (fun I : Finset (Fin G.edgeFinset.card) =>
        fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))) '' (T : Set _) := by
      ext F
      simp only [Set.mem_image, Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and,
        S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hFG, hAcyc, hXF⟩
        let I : Finset (Fin G.edgeFinset.card) :=
          Finset.univ.filter fun i => (eEquiv.symm i : Sym2 V) ∈ F.edgeSet
        have hF_eq : fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V)) = F := by
          ext a b
          simp only [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image, I, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, hi, hEq⟩, _⟩
            exact F.mem_edgeSet.mp (hEq ▸ hi)
          · intro hab
            have hG : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hFG hab)
            refine ⟨⟨eEquiv ⟨s(a, b), hG⟩, ?_, ?_⟩, hab.ne⟩
            · simpa using hab
            · simp
        refine ⟨I, ⟨?_, (hX I).mp (by rwa [hF_eq])⟩, hF_eq⟩
        show (fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))).IsAcyclic
        rwa [hF_eq]
      · rintro ⟨I, ⟨hI, hXI⟩, rfl⟩
        refine ⟨?_, hI, (hX I).mpr hXI⟩
        intro a b hab
        have hmem := (hmem_toGraph I s(a, b)).mp hab
        obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hmem
        have hG := G.mem_edgeFinset.mp (eEquiv.symm i).2
        rw [hiEq] at hG
        exact hG
    have hinj : Function.Injective (fun I : Finset (Fin G.edgeFinset.card) =>
        fromEdgeSet (I.image (fun i => (eEquiv.symm i : Sym2 V)) : Set (Sym2 V))) := by
      intro I₁ I₂ hEq
      dsimp only at hEq
      ext i
      have h1 : (eEquiv.symm i : Sym2 V) ∈
          (fromEdgeSet (I₁.image (fun j => (eEquiv.symm j : Sym2 V)) : Set (Sym2 V))).edgeSet ↔
          (eEquiv.symm i : Sym2 V) ∈
          (fromEdgeSet (I₂.image (fun j => (eEquiv.symm j : Sym2 V)) : Set (Sym2 V))).edgeSet := by
        rw [hEq]
      rw [hmem_toGraph, hmem_toGraph] at h1
      have hinj_img : Function.Injective (fun j : Fin G.edgeFinset.card => (eEquiv.symm j : Sym2 V)) :=
        fun a b h => eEquiv.symm.injective (Subtype.ext h)
      simpa [Finset.mem_image, hinj_img.eq_iff] using h1
    change S.ncard = T.card
    rw [hS_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hmem_iff : ∀ (I : Finset (Fin G.edgeFinset.card)) (i : Fin G.edgeFinset.card),
      (eEquiv.symm i : Sym2 V) ∈
        (fromEdgeSet (I.image (fun j => (eEquiv.symm j : Sym2 V)) : Set (Sym2 V))).edgeSet ↔
      i ∈ I := by
    intro I i
    rw [hmem_toGraph]
    have hinj_img : Function.Injective (fun j : Fin G.edgeFinset.card => (eEquiv.symm j : Sym2 V)) :=
      fun a b h => eEquiv.symm.injective (Subtype.ext h)
    simp [Finset.mem_image, hinj_img.eq_iff]
  have hN0 : numForests G ∅ = (Finset.univ.filter fun I : Finset (Fin G.edgeFinset.card) => M.indep I).card := by
    have h := hcount ∅ ∅ (fun I => by simp)
    simpa using h
  have hNe : numForests G {e} = (Finset.univ.filter fun I : Finset (Fin G.edgeFinset.card) => M.indep I ∧ ie ∈ I).card := by
    have h := hcount {e} {ie} (fun I => by
      simp only [Set.singleton_subset_iff, Finset.singleton_subset_iff]
      have : (eEquiv.symm ie : Sym2 V) = e := by simp [ie]
      rw [← this]; exact hmem_iff I ie)
    simpa using h
  have hNf : numForests G {f} = (Finset.univ.filter fun I : Finset (Fin G.edgeFinset.card) => M.indep I ∧ if' ∈ I).card := by
    have h := hcount {f} {if'} (fun I => by
      simp only [Set.singleton_subset_iff, Finset.singleton_subset_iff]
      have : (eEquiv.symm if' : Sym2 V) = f := by simp [if']
      rw [← this]; exact hmem_iff I if')
    simpa using h
  have hNef : numForests G {e, f} =
      (Finset.univ.filter fun I : Finset (Fin G.edgeFinset.card) => M.indep I ∧ ie ∈ I ∧ if' ∈ I).card := by
    have h := hcount {e, f} {ie, if'} (fun I => by
      have he_eq : (eEquiv.symm ie : Sym2 V) = e := by simp [ie]
      have hf_eq : (eEquiv.symm if' : Sym2 V) = f := by simp [if']
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      rw [← he_eq, ← hf_eq, hmem_iff I ie, hmem_iff I if'])
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using h
  have hreal := finMatroid_factor_two M ie if' hief
  rw [← hNef, ← hN0, ← hNe, ← hNf] at hreal
  exact_mod_cast hreal

end UniformForests
