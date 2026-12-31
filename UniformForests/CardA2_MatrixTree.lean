module

public import UniformForests.CardA1_Incidence

@[expose] public section

open SimpleGraph Matrix Finset
open scoped BigOperators

namespace UniformForests

/-! ### Part 1: Self-contained Cauchy–Binet Formula -/

private lemma perm_sign_sq_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] (σ : Equiv.Perm m) :
    ((Equiv.Perm.sign σ : ℤ) : R) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]

/-- Independence of `(det (A.submatrix id (Subtype.val ∘ e)))^2` from the choice of
    bijection `e : m ≃ s`. -/
theorem det_submatrix_sq_indep {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix m n R) (s : Finset n) (e₁ e₂ : m ≃ s) :
    ((A.submatrix id (fun j => (e₁ j : n))).det) ^ 2 =
    ((A.submatrix id (fun j => (e₂ j : n))).det) ^ 2 := by
  let σ : Equiv.Perm m := e₁.trans e₂.symm
  have hsub : A.submatrix id (fun j => (e₁ j : n)) =
      (A.submatrix id (fun j => (e₂ j : n))).submatrix id σ := by
    ext i j
    simp [σ, Matrix.submatrix_apply]
  rw [hsub, Matrix.det_permute', mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]

/-- **Cauchy–Binet formula** over any commutative ring `R`, indexed by `m`-element
    subsets of `n`. -/
theorem cauchy_binet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det =
      ∑ s : {s : Finset n // s.card = Fintype.card m},
        let e := Fintype.equivOfCardEq (by simp [s.2] : Fintype.card m = Fintype.card s.1)
        (A.submatrix id (fun j => (e j : n))).det *
        (B.submatrix (fun j => (e j : n)) id).det := by
  have h_expand :
      (A * B).det = ∑ f : m → n, (A.submatrix id f).det * ∏ i : m, B (f i) i := by
    rw [Matrix.det_apply']
    calc ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : R) * ∏ i : m, (A * B) (σ i) i
        = ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : R) *
            ∏ i : m, ∑ k : n, A (σ i) k * B k i := by
          simp [Matrix.mul_apply]
      _ = ∑ σ : Equiv.Perm m, ∑ f : m → n,
            (Equiv.Perm.sign σ : R) * ((∏ i : m, A (σ i) (f i)) * (∏ i : m, B (f i) i)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Fintype.prod_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_mul_distrib]
      _ = ∑ f : m → n, ∑ σ : Equiv.Perm m,
            ((Equiv.Perm.sign σ : R) * ∏ i : m, A (σ i) (f i)) * ∏ i : m, B (f i) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
          ring
      _ = ∑ f : m → n, (A.submatrix id f).det * ∏ i : m, B (f i) i := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Finset.sum_mul, Matrix.det_apply']
          simp [Matrix.submatrix_apply]
  rw [h_expand]
  have h_inj :
      ∑ f : m → n, (A.submatrix id f).det * ∏ i : m, B (f i) i =
        ∑ f : {f : m → n // Function.Injective f},
          (A.submatrix id f.1).det * ∏ i : m, B (f.1 i) i := by
    have h1 :
        ∑ f : m → n, (A.submatrix id f).det * ∏ i : m, B (f i) i =
          ∑ f ∈ Finset.univ.filter (fun f : m → n => Function.Injective f),
            (A.submatrix id f).det * ∏ i : m, B (f i) i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have ⟨i, j, hij_eq, hij_ne⟩ : ∃ i j : m, f i = f j ∧ i ≠ j := by
        simpa [Function.Injective] using hf
      have hdet0 : (A.submatrix id f).det = 0 := by
        rw [← Matrix.det_transpose]
        exact Matrix.det_zero_of_row_eq hij_ne (by ext k; simp [Matrix.submatrix_apply, hij_eq])
      simp [hdet0]
    rw [h1]
    exact Finset.sum_subtype (Finset.univ.filter fun f : m → n => Function.Injective f)
      (p := Function.Injective) (fun _ => by simp)
      (fun f => (A.submatrix id f).det * ∏ i : m, B (f i) i)
  rw [h_inj]
  let imgOf : {f : m → n // Function.Injective f} → {s : Finset n // s.card = Fintype.card m} :=
    fun f => ⟨Finset.image f.1 Finset.univ, by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_univ]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := imgOf) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  let e : m ≃ s.1 := Fintype.equivOfCardEq (by simp [s.2] : Fintype.card m = Fintype.card s.1)
  let f₀ : m → n := fun j => (e j : n)
  have hf₀_inj : Function.Injective f₀ := Subtype.val_injective.comp e.injective
  have hfiber :
      ∑ f ∈ Finset.univ.filter (fun f : {f : m → n // Function.Injective f} => imgOf f = s),
          (A.submatrix id f.1).det * ∏ i : m, B (f.1 i) i =
        ∑ τ : Equiv.Perm m,
          (A.submatrix id (f₀ ∘ τ)).det * ∏ i : m, B (f₀ (τ i)) i := by
    symm
    refine Finset.sum_bij
      (fun (τ : Equiv.Perm m) _ =>
        ⟨f₀ ∘ τ, hf₀_inj.comp τ.injective⟩)
      (fun τ _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, imgOf, Subtype.ext_iff]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨j, rfl⟩; exact (e (τ j)).2
        · intro hx
          refine ⟨τ.symm (e.symm ⟨x, hx⟩), by simp [f₀]⟩)
      (fun τ₁ _ τ₂ _ h => by
        ext i
        have hi : f₀ (τ₁ i) = f₀ (τ₂ i) := congrFun (congrArg Subtype.val h) i
        exact hf₀_inj hi)
      (fun f hf => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, imgOf, Subtype.ext_iff] at hf
        have hmem : ∀ i : m, f.1 i ∈ s.1 := fun i => by
          rw [← hf]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        let g : m → m := fun i => e.symm ⟨f.1 i, hmem i⟩
        have hg_inj : Function.Injective g := fun i j hij => by
          apply f.2
          have := congrArg (fun k => (e k : n)) hij
          simpa [g] using this
        have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
        refine ⟨Equiv.ofBijective g hg_bij, Finset.mem_univ _, ?_⟩
        ext i
        simp [f₀, g])
      (fun _ _ => rfl)
  rw [hfiber]
  calc ∑ τ : Equiv.Perm m, (A.submatrix id (f₀ ∘ τ)).det * ∏ i : m, B (f₀ (τ i)) i
      = ∑ τ : Equiv.Perm m,
          ((Equiv.Perm.sign τ : R) * (A.submatrix id f₀).det) * ∏ i : m, B (f₀ (τ i)) i := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hcomp : A.submatrix id (f₀ ∘ τ) = (A.submatrix id f₀).submatrix id τ := by
          ext i j; rfl
        rw [hcomp, Matrix.det_permute']
    _ = (A.submatrix id f₀).det *
          ∑ τ : Equiv.Perm m, (Equiv.Perm.sign τ : R) * ∏ i : m, B (f₀ (τ i)) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
    _ = (A.submatrix id f₀).det * (B.submatrix f₀ id).det := by
        congr 1
        rw [Matrix.det_apply']
        simp [Matrix.submatrix_apply]

/-- Specialization of Cauchy–Binet to `A * Aᵀ`. -/
theorem cauchy_binet_self_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R] (A : Matrix m n R) :
    (A * Aᵀ).det =
      ∑ s : {s : Finset n // s.card = Fintype.card m},
        let e := Fintype.equivOfCardEq (by simp [s.2] : Fintype.card m = Fintype.card s.1)
        ((A.submatrix id (fun j => (e j : n))).det) ^ 2 := by
  rw [cauchy_binet A Aᵀ]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  let e : m ≃ s.1 := Fintype.equivOfCardEq (by simp [s.2] : Fintype.card m = Fintype.card s.1)
  have htr : Aᵀ.submatrix (fun j => (e j : n)) id = (A.submatrix id (fun j => (e j : n)))ᵀ := by
    ext i j; rfl
  change (A.submatrix id (fun j => (e j : n))).det * (Aᵀ.submatrix (fun j => (e j : n)) id).det =
    (A.submatrix id (fun j => (e j : n))).det ^ 2
  rw [htr, Matrix.det_transpose, sq]

/-! ### Part 2: Oriented Edge Vector Helpers & Unimodularity -/

private lemma orientedEdgeVec_eq_zero_of_notMem {V : Type*} [LinearOrder V]
    {x : V} {e : Sym2 V} (h : x ∉ e) :
    orientedEdgeVec e x = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [orientedEdgeVec, Sym2.lift_mk]
    by_cases huv : u = v
    · simp [huv]
    · have hmin : x ≠ min u v := by
        rcases min_choice u v with hm | hm <;> simp [hm, h.1, h.2]
      have hmax : x ≠ max u v := by
        rcases max_choice u v with hm | hm <;> simp [hm, h.1, h.2]
      simp [huv, hmin, hmax]

private lemma orientedEdgeVec_sq_eq_one_of_mem {V : Type*} [LinearOrder V]
    {x : V} {e : Sym2 V} (hmem : x ∈ e) (hnd : ¬ e.IsDiag) :
    orientedEdgeVec e x ^ 2 = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    simp only [Sym2.mem_iff] at hmem
    simp only [orientedEdgeVec, Sym2.lift_mk, huv, ↓reduceIte]
    rcases hmem with rfl | rfl
    · by_cases hle : x ≤ v
      · simp [min_eq_left hle]
      · have hlt : v < x := lt_of_not_ge hle
        simp [min_eq_right hlt.le, max_eq_left hlt.le, huv]
    · by_cases hle : u ≤ x
      · simp [min_eq_left hle, max_eq_right hle, huv.symm]
      · have hlt : x < u := lt_of_not_ge hle
        simp [min_eq_right hlt.le]

private lemma orientedEdgeVec_add_eq_zero {V : Type*} [LinearOrder V]
    {u v : V} (huv : u ≠ v) :
    orientedEdgeVec s(u, v) u + orientedEdgeVec s(u, v) v = 0 := by
  simp only [orientedEdgeVec, Sym2.lift_mk, huv, ↓reduceIte]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · simp [min_eq_left hlt.le, max_eq_right hlt.le, huv.symm]
  · simp [min_eq_right hgt.le, max_eq_left hgt.le, huv]

private lemma orientedEdgeVec_map_subtype {V : Type*} [LinearOrder V] {w : V}
    (f : Sym2 {v : V // v ≠ w}) (x : {v : V // v ≠ w}) :
    orientedEdgeVec (Sym2.map Subtype.val f) x.1 = orientedEdgeVec f x := by
  induction f using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, orientedEdgeVec, Sym2.lift_mk]
    by_cases h : a = b
    · simp [h]
    · have hval : a.1 ≠ b.1 := fun heq => h (Subtype.ext heq)
      have hmin : (min a b).1 = min a.1 b.1 := by
        rcases le_total a b with hab | hba
        · have hab' : a.1 ≤ b.1 := hab
          simp [min_eq_left hab, min_eq_left hab']
        · have hba' : b.1 ≤ a.1 := hba
          simp [min_eq_right hba, min_eq_right hba']
      have hmax : (max a b).1 = max a.1 b.1 := by
        rcases le_total a b with hab | hba
        · have hab' : a.1 ≤ b.1 := hab
          simp [max_eq_right hab, max_eq_right hab']
        · have hba' : b.1 ≤ a.1 := hba
          simp [max_eq_left hba, max_eq_left hba']
      simp [h, hval, ← hmin, ← hmax, Subtype.ext_iff]

/-- Intrinsic square submatrix of the reduced oriented incidence matrix indexed by a
    vertex subset `{v : V // v ≠ r}` and an edge finset `S` via a bijection `e`. -/
def edgeSubmatrix {V : Type*} [Fintype V] [LinearOrder V] (r : V) (S : Finset (Sym2 V))
    (e : {v : V // v ≠ r} ≃ S) :
    Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℝ :=
  fun u j => orientedEdgeVec (e j).1 u.1

/-- **Unimodularity (tree case)**: for any finite tree `H = fromEdgeSet S` on `V` with root `r`,
    every square submatrix of the reduced oriented incidence matrix has `det^2 = 1`. -/
theorem det_edgeSubmatrix_sq_eq_one_of_isTree :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [LinearOrder V] (_ : Fintype.card V = k)
      (r : V) (S : Finset (Sym2 V)) (_ : ∀ f ∈ S, ¬ f.IsDiag)
      (e : {v : V // v ≠ r} ≃ S)
      (_ : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsTree),
      (edgeSubmatrix r S e).det ^ 2 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ _ hk r S hnd e hT
    classical
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
    have hH_edgeSet : H.edgeSet = (S : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext f
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
      exact ⟨fun h => h.1, fun hf => ⟨hf, hnd f hf⟩⟩
    by_cases hle1 : k ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hk ▸ hle1)
      have : IsEmpty {v : V // v ≠ r} := ⟨fun v => v.2 (Subsingleton.elim v.1 r)⟩
      simp [Matrix.det_isEmpty]
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₁, u₂, hu_ne, hu₁_deg, hu₂_deg⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨w, hw_ne, hw_deg⟩ : ∃ w : V, w ≠ r ∧ H.degree w = 1 := by
      by_cases h1 : u₁ ≠ r
      · exact ⟨u₁, h1, hu₁_deg⟩
      · push Not at h1
        exact ⟨u₂, h1 ▸ hu_ne.symm, hu₂_deg⟩
    obtain ⟨p, hp_adj, hp_uniq⟩ :=
      (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := H) (v := w)).mp hw_deg
    let e₀ : Sym2 V := s(w, p)
    have he₀_mem : e₀ ∈ S := by
      have : e₀ ∈ H.edgeSet := hp_adj
      rwa [hH_edgeSet] at this
    have he₀_not_diag : ¬ e₀.IsDiag := hnd e₀ he₀_mem
    have hw_unique_edge : ∀ f ∈ S, w ∈ f → f = e₀ := by
      intro f hf hw_in
      have hf_edge : f ∈ H.edgeSet := by rwa [hH_edgeSet]
      induction f using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hw_in
        rcases hw_in with rfl | rfl
        · have hadj : H.Adj w b := hf_edge
          rw [hp_uniq b hadj]
        · have hadj : H.Adj w a := hf_edge.symm
          rw [hp_uniq a hadj, Sym2.eq_swap]
    let i₀ : {v : V // v ≠ r} := ⟨w, hw_ne⟩
    let j₀ : {v : V // v ≠ r} := e.symm ⟨e₀, he₀_mem⟩
    have hcard_pos : 0 < Fintype.card {v : V // v ≠ r} := Fintype.card_pos_iff.mpr ⟨i₀⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
    let eqv : Fin (n + 1) ≃ {v : V // v ≠ r} := (Fintype.equivFinOfCardEq hn).symm
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (edgeSubmatrix r S e).submatrix eqv eqv
    have hM_det : M.det = (edgeSubmatrix r S e).det :=
      Matrix.det_submatrix_equiv_self eqv (edgeSubmatrix r S e)
    let fi₀ : Fin (n + 1) := eqv.symm i₀
    let fj₀ : Fin (n + 1) := eqv.symm j₀
    have hrow_exp : M.det =
        (-1 : ℝ) ^ ((fi₀ : ℕ) + (fj₀ : ℕ)) * M fi₀ fj₀ *
          (M.submatrix fi₀.succAbove fj₀.succAbove).det := by
      rw [Matrix.det_succ_row M fi₀]
      rw [Finset.sum_eq_single fj₀]
      · intro j _ hj
        have hne_e : (e (eqv j)).1 ≠ e₀ := by
          intro heq
          apply hj
          apply eqv.injective
          have : e (eqv j) = ⟨e₀, he₀_mem⟩ := Subtype.ext heq
          have : eqv j = j₀ := by
            simpa [j₀] using congrArg e.symm this
          simpa [fj₀] using this
        have hnotMem : w ∉ (e (eqv j)).1 := fun hmem =>
          hne_e (hw_unique_edge _ (e (eqv j)).2 hmem)
        have hzero : M fi₀ j = 0 := by
          simp only [M, Matrix.submatrix_apply, edgeSubmatrix, fi₀, Equiv.apply_symm_apply, i₀]
          exact orientedEdgeVec_eq_zero_of_notMem hnotMem
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ fj₀) h
    have hM_entry_sq : (M fi₀ fj₀) ^ 2 = 1 := by
      simp only [M, Matrix.submatrix_apply, edgeSubmatrix, fi₀, fj₀,
        Equiv.apply_symm_apply, i₀, j₀]
      exact orientedEdgeVec_sq_eq_one_of_mem (by simp [e₀]) he₀_not_diag
    have hsq_red : (edgeSubmatrix r S e).det ^ 2 =
        (M.submatrix fi₀.succAbove fj₀.succAbove).det ^ 2 := by
      have hsign_sq : ((-1 : ℝ) ^ ((fi₀ : ℕ) + (fj₀ : ℕ))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [← hM_det, hrow_exp, mul_pow, mul_pow, hM_entry_sq, hsign_sq, one_mul, one_mul]
    rw [hsq_red]
    let V' := {v : V // v ≠ w}
    let H' : SimpleGraph V' := H.induce {w}ᶜ
    let r' : V' := ⟨r, hw_ne.symm⟩
    let S' : Finset (Sym2 V') := H'.edgeFinset
    have hnd' : ∀ f ∈ S', ¬ f.IsDiag := fun f hf => by
      have : f ∈ H'.edgeSet := by simpa [S'] using hf
      exact H'.not_isDiag_of_mem_edgeSet this
    have hT' : (SimpleGraph.fromEdgeSet (S' : Set (Sym2 V'))).IsTree := by
      have heq_graph : SimpleGraph.fromEdgeSet (S' : Set (Sym2 V')) = H' := by
        simp [S']
      rw [heq_graph]
      exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hw_deg,
        hT.isAcyclic.induce {w}ᶜ⟩
    have hcard_lt : Fintype.card V' < k := by
      rw [← hk]
      exact Fintype.card_subtype_lt (x := w) (by simp)
    let rowEquiv : Fin n ≃ {v' : V' // v' ≠ r'} :=
      { toFun := fun a =>
          ⟨⟨(eqv (fi₀.succAbove a)).1, fun hw => by
            have := Fin.succAbove_ne fi₀ a
            apply this
            apply eqv.injective
            ext; simpa [fi₀, i₀] using hw⟩,
          fun hr => (eqv (fi₀.succAbove a)).2 (congrArg Subtype.val hr)⟩
        invFun := fun v =>
          let x : Fin (n + 1) := eqv.symm ⟨v.1.1, fun hr => v.2 (Subtype.ext hr)⟩
          have hx : x ≠ fi₀ := fun heq => by
            have : v.1.1 = w := by
              have := congrArg (fun t => (eqv t).1) heq
              simpa [x, fi₀, i₀] using this
            exact v.1.2 this
          Classical.choose (Fin.exists_succAbove_eq hx)
        left_inv := fun a => by
          apply Fin.succAbove_right_injective (p := fi₀)
          have hx : eqv.symm ⟨(eqv (fi₀.succAbove a)).1, (eqv (fi₀.succAbove a)).2⟩ ≠ fi₀ := by
            intro heq
            exact Fin.succAbove_ne fi₀ a (by simpa [fi₀, i₀] using congrArg id heq)
          have h := Classical.choose_spec (Fin.exists_succAbove_eq hx)
          simp [h]
        right_inv := fun v => by
          apply Subtype.ext; apply Subtype.ext
          have hx : eqv.symm ⟨v.1.1, fun hr => v.2 (Subtype.ext hr)⟩ ≠ fi₀ := fun heq => by
            have : v.1.1 = w := by
              have := congrArg (fun t => (eqv t).1) heq
              simpa [fi₀, i₀] using this
            exact v.1.2 this
          have h := Classical.choose_spec (Fin.exists_succAbove_eq hx)
          change (eqv (fi₀.succAbove (Classical.choose (Fin.exists_succAbove_eq hx)))).1 = v.1.1
          rw [h]
          simp }
    have hmap_mem : ∀ a : Fin n, (e (eqv (fj₀.succAbove a))).1 ∈ S ∧
        w ∉ (e (eqv (fj₀.succAbove a))).1 := fun a => by
      refine ⟨(e (eqv (fj₀.succAbove a))).2, fun hmem => ?_⟩
      have heq := hw_unique_edge _ (e (eqv (fj₀.succAbove a))).2 hmem
      have : eqv (fj₀.succAbove a) = j₀ := by
        simpa [j₀] using congrArg e.symm (Subtype.ext heq : e (eqv (fj₀.succAbove a)) = ⟨e₀, he₀_mem⟩)
      exact Fin.succAbove_ne fj₀ a (by simpa [fj₀] using congrArg eqv.symm this)
    let proj : V → V' := fun x => if h : x ≠ w then ⟨x, h⟩ else r'
    have hproj_val : ∀ f : Sym2 V, w ∉ f → Sym2.map Subtype.val (Sym2.map proj f) = f := by
      intro f hw_not
      induction f using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff, not_or] at hw_not
        have hu : u ≠ w := Ne.symm hw_not.1
        have hv : v ≠ w := Ne.symm hw_not.2
        simp [Sym2.map_mk, proj, hu, hv]
    have hproj_mem : ∀ f : Sym2 V, f ∈ S → w ∉ f → Sym2.map proj f ∈ S' := by
      intro f hf hw_not
      induction f using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff, not_or] at hw_not
        have hu : u ≠ w := Ne.symm hw_not.1
        have hv : v ≠ w := Ne.symm hw_not.2
        have hadj : H.Adj u v := by
          have : s(u, v) ∈ H.edgeSet := by rwa [hH_edgeSet]
          exact this
        rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
        simp only [proj, dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
        exact hadj
    let colToS' : Fin n → S' := fun a =>
      ⟨Sym2.map proj (e (eqv (fj₀.succAbove a))).1,
        hproj_mem _ (hmap_mem a).1 (hmap_mem a).2⟩
    have hcol_inj : Function.Injective colToS' := fun a b hab => by
      have hm : Sym2.map Subtype.val (colToS' a).1 = Sym2.map Subtype.val (colToS' b).1 :=
        congrArg (fun t : S' => Sym2.map Subtype.val t.1) hab
      dsimp only [colToS'] at hm
      rw [hproj_val _ (hmap_mem a).2, hproj_val _ (hmap_mem b).2] at hm
      exact Fin.succAbove_right_injective (p := fj₀)
        (eqv.injective (e.injective (Subtype.ext hm)))
    have hcol_surj : Function.Surjective colToS' := fun f' => by
      have hf'_edge : f'.1 ∈ H'.edgeSet := SimpleGraph.mem_edgeFinset.mp f'.2
      have hval_mem : Sym2.map Subtype.val f'.1 ∈ S := by
        have hmem_H : Sym2.map Subtype.val f'.1 ∈ H.edgeSet := by
          rcases f' with ⟨f, hf⟩
          induction f using Sym2.ind with
          | _ u v =>
            have : H'.Adj u v := hf'_edge
            rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
            exact this
        have hmem_coe : Sym2.map Subtype.val f'.1 ∈ (S : Set (Sym2 V)) := by
          rwa [← hH_edgeSet]
        exact hmem_coe
      have hval_ne : Sym2.map Subtype.val f'.1 ≠ e₀ := fun heq => by
        have hw_in : w ∈ Sym2.map Subtype.val f'.1 := by rw [heq]; simp [e₀]
        rcases f' with ⟨f, _⟩
        induction f using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hw_in
          rcases hw_in with h | h
          · exact u.2 h.symm
          · exact v.2 h.symm
      let x : Fin (n + 1) := eqv.symm (e.symm ⟨Sym2.map Subtype.val f'.1, hval_mem⟩)
      have hx : x ≠ fj₀ := fun heq => by
        apply hval_ne
        have := congrArg (fun t => (e (eqv t)).1) heq
        simpa [x, fj₀, j₀] using this
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hx
      refine ⟨a, Subtype.ext ?_⟩
      apply Sym2.map.injective Subtype.val_injective
      dsimp only [colToS']
      rw [hproj_val _ (hmap_mem a).2]
      have := congrArg (fun t => (e (eqv t)).1) ha
      simpa [x] using this
    let colEquiv : Fin n ≃ S' := Equiv.ofBijective colToS' ⟨hcol_inj, hcol_surj⟩
    let e' : {v' : V' // v' ≠ r'} ≃ S' := rowEquiv.symm.trans colEquiv
    have hminor_eq : M.submatrix fi₀.succAbove fj₀.succAbove =
        (edgeSubmatrix r' S' e').submatrix rowEquiv rowEquiv := by
      ext a b
      have hcol_b : (e' (rowEquiv b)).1 = Sym2.map proj (e (eqv (fj₀.succAbove b))).1 := by
        simp only [e', Equiv.trans_apply, Equiv.symm_apply_apply, colEquiv]
        rfl
      simp only [Matrix.submatrix_apply, M, edgeSubmatrix]
      rw [hcol_b, ← orientedEdgeVec_map_subtype, hproj_val _ (hmap_mem b).2]
      rfl
    rw [hminor_eq, Matrix.det_submatrix_equiv_self rowEquiv (edgeSubmatrix r' S' e')]
    convert ih (Fintype.card V') hcard_lt rfl r' S' hnd' e' hT'

/-- **Unimodularity (non-tree case)**: if `S` has `|V| - 1` non-loop edges and
    `H = fromEdgeSet S` is NOT a tree, then `H` is disconnected and the rows in any
    component not containing `r` sum to `0`, so the submatrix determinant is `0`. -/
theorem det_edgeSubmatrix_eq_zero_of_not_isTree {V : Type*} [Fintype V] [LinearOrder V]
    (r : V) (S : Finset (Sym2 V)) (hnd : ∀ f ∈ S, ¬ f.IsDiag)
    (e : {v : V // v ≠ r} ≃ S)
    (hnotT : ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsTree) :
    (edgeSubmatrix r S e).det = 0 := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hH_edgeSet : H.edgeSet = (S : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext f
    simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨fun h => h.1, fun hf => ⟨hf, hnd f hf⟩⟩
  have : Nonempty V := ⟨r⟩
  have hcard_eq : Nat.card H.edgeSet + 1 = Nat.card V := by
    rw [hH_edgeSet, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      ← Fintype.card_coe, ← Fintype.card_congr e]
    rw [show Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]]
    exact Nat.sub_add_cancel Fintype.card_pos
  have hnotConn : ¬ H.Connected := fun hconn =>
    hnotT (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_eq⟩)
  have hnotPre : ¬ H.Preconnected := fun hpre => hnotConn ⟨hpre⟩
  obtain ⟨x, hx_not_reach⟩ : ∃ x : V, ¬ H.Reachable x r := by
    by_contra hall
    push Not at hall
    apply hnotPre
    intro a b
    exact (hall a).trans (hall b).symm
  have hx_ne_r : x ≠ r := by
    rintro rfl
    exact hx_not_reach (SimpleGraph.Reachable.refl x)
  let C : Finset {v : V // v ≠ r} := Finset.univ.filter fun v => H.Reachable x v.1
  let w : {v : V // v ≠ r} → ℝ := fun v => if v ∈ C then 1 else 0
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨x, hx_ne_r⟩
    simp [w, C] at h1
  have hvecMul_zero : w ᵥ* (edgeSubmatrix r S e) = 0 := by
    ext j
    simp only [vecMul, dotProduct, Pi.zero_apply, w, edgeSubmatrix, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter]
    have hf_edge : (e j).1 ∈ H.edgeSet := by rw [hH_edgeSet]; exact (e j).2
    induction hfj : (e j).1 using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := by simpa [hfj] using hf_edge
      have huv : u ≠ v := hadj.ne
      by_cases huC : H.Reachable x u
      · have hvC : H.Reachable x v := huC.trans hadj.reachable
        have hu_ne_r : u ≠ r := fun hr => hx_not_reach (hr ▸ huC)
        have hv_ne_r : v ≠ r := fun hr => hx_not_reach (hr ▸ hvC)
        let u' : {z : V // z ≠ r} := ⟨u, hu_ne_r⟩
        let v' : {z : V // z ≠ r} := ⟨v, hv_ne_r⟩
        have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
        have hsub : ({u', v'} : Finset {z : V // z ≠ r}) ⊆ C := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [C, u', v', huC, hvC]
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair huv']
          exact orientedEdgeVec_add_eq_zero huv
        · intro z _ hz_not
          apply orientedEdgeVec_eq_zero_of_notMem
          simp only [Sym2.mem_iff, not_or]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
          exact ⟨fun h => hz_not.1 (Subtype.ext h), fun h => hz_not.2 (Subtype.ext h)⟩
      · have hvC : ¬ H.Reachable x v := fun hv => huC (hv.trans hadj.symm.reachable)
        refine Finset.sum_eq_zero fun z hz => ?_
        have hxz : H.Reachable x z.1 := (Finset.mem_filter.mp hz).2
        apply orientedEdgeVec_eq_zero_of_notMem
        simp only [Sym2.mem_iff, not_or]
        exact ⟨fun h => huC (h ▸ hxz), fun h => hvC (h ▸ hxz)⟩
  by_contra hdet_ne
  have hunit : IsUnit (edgeSubmatrix r S e).det := isUnit_iff_ne_zero.mpr hdet_ne
  have htr_unit : IsUnit (edgeSubmatrix r S e)ᵀ.det := by rwa [Matrix.det_transpose]
  have hinj : Function.Injective (edgeSubmatrix r S e)ᵀ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr htr_unit)
  have hmul : (edgeSubmatrix r S e)ᵀ *ᵥ w = (edgeSubmatrix r S e)ᵀ *ᵥ 0 := by
    rw [Matrix.mulVec_zero, Matrix.mulVec_transpose, hvecMul_zero]
  exact hw_ne (hinj hmul)

/-! ### Part 3: Kirchhoff's Matrix-Tree Theorem -/

/-- **Kirchhoff's Matrix-Tree Theorem**: for any finite simple graph `G` and vertex `r`,
    the determinant of the reduced Laplacian matrix equals the number of spanning trees of `G`. -/
theorem matrix_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (reducedLapMatrix G r).det =
      ({T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard : ℝ) := by
  classical
  let instLO : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ : LinearOrder V := instLO
  have hL_eq : reducedLapMatrix G r =
      @reducedLapMatrix V _ instLO.toDecidableEq G _ r := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hL_eq, @reducedLapMatrix_eq_mul_transpose V _ instLO G _ r,
    cauchy_binet_self_transpose (@reducedIncMatrix V instLO G _ r)]
  let Good : Finset {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ r}} :=
    Finset.univ.filter fun s =>
      (s.1 : Set (Sym2 V)) ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 V))).IsTree
  have hsum_eq :
      (∑ s : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ r}},
        let e := Fintype.equivOfCardEq
          (by simp [s.2] : Fintype.card {v : V // v ≠ r} = Fintype.card s.1)
        ((reducedIncMatrix G r).submatrix id (fun j => (e j : Sym2 V))).det ^ 2) =
      (Good.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ Good)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
      · simp
      · intro s hs
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        dsimp only
        let e := Fintype.equivOfCardEq
          (by simp [s.2] : Fintype.card {v : V // v ≠ r} = Fintype.card s.1)
        have hsub_eq :
            (reducedIncMatrix G r).submatrix id (fun j => (e j : Sym2 V)) =
              edgeSubmatrix r s.1 e := by
          ext u j
          have hmem : (e j).1 ∈ G.edgeSet := hs.1 (e j).2
          simp [Matrix.submatrix_apply, reducedIncMatrix, orientedIncMatrix, edgeSubmatrix, hmem]
        rw [hsub_eq]
        have hnd : ∀ f ∈ s.1, ¬ f.IsDiag := fun f hf => G.not_isDiag_of_mem_edgeSet (hs.1 hf)
        convert det_edgeSubmatrix_sq_eq_one_of_isTree (Fintype.card V) rfl r s.1 hnd e hs.2
    · intro s _ hs
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hs
      dsimp only
      let e := Fintype.equivOfCardEq
        (by simp [s.2] : Fintype.card {v : V // v ≠ r} = Fintype.card s.1)
      by_cases hsubG : (s.1 : Set (Sym2 V)) ⊆ G.edgeSet
      · have hnotT : ¬ (SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 V))).IsTree := hs hsubG
        have hsub_eq :
            (reducedIncMatrix G r).submatrix id (fun j => (e j : Sym2 V)) =
              edgeSubmatrix r s.1 e := by
          ext u j
          have hmem : (e j).1 ∈ G.edgeSet := hsubG (e j).2
          simp [Matrix.submatrix_apply, reducedIncMatrix, orientedIncMatrix, edgeSubmatrix, hmem]
        rw [hsub_eq]
        have hnd : ∀ f ∈ s.1, ¬ f.IsDiag := fun f hf => G.not_isDiag_of_mem_edgeSet (hsubG hf)
        have hdet0 : (edgeSubmatrix r s.1 e).det = 0 := by
          convert det_edgeSubmatrix_eq_zero_of_not_isTree r s.1 hnd e hnotT
        rw [hdet0, zero_pow two_ne_zero]
      · rw [Set.not_subset] at hsubG
        obtain ⟨f₀, hf₀_mem, hf₀_notG⟩ := hsubG
        let j₀ : {v : V // v ≠ r} := e.symm ⟨f₀, hf₀_mem⟩
        have hcol0 : ∀ u : {v : V // v ≠ r},
            ((reducedIncMatrix G r).submatrix id (fun j => (e j : Sym2 V))) u j₀ = 0 := by
          intro u
          simp [Matrix.submatrix_apply, reducedIncMatrix, orientedIncMatrix, j₀, hf₀_notG]
        have hdet0 : ((reducedIncMatrix G r).submatrix id (fun j => (e j : Sym2 V))).det = 0 :=
          Matrix.det_eq_zero_of_column_eq_zero j₀ hcol0
        change ((reducedIncMatrix G r).submatrix id (fun j => (e j : Sym2 V))).det ^ 2 = 0
        rw [hdet0, zero_pow two_ne_zero]
  rw [hsum_eq]
  congr 1
  -- Bijection between `Good` and `{T : SimpleGraph V | T ≤ G ∧ T.IsTree}.toFinset`.
  rw [Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun s _ => SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 V))) ?_ ?_ ?_
  · intro s hs
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, hs.2⟩
    rw [← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset.trans hs.1
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    have h1 : (SimpleGraph.fromEdgeSet (s₁.1 : Set (Sym2 V))).edgeSet = (s₁.1 : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext f
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
      exact ⟨fun h => h.1, fun hf => ⟨hf, G.not_isDiag_of_mem_edgeSet (hs₁.1 hf)⟩⟩
    have h2 : (SimpleGraph.fromEdgeSet (s₂.1 : Set (Sym2 V))).edgeSet = (s₂.1 : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext f
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
      exact ⟨fun h => h.1, fun hf => ⟨hf, G.not_isDiag_of_mem_edgeSet (hs₂.1 hf)⟩⟩
    apply Subtype.ext
    have hset : (s₁.1 : Set (Sym2 V)) = (s₂.1 : Set (Sym2 V)) := by
      rw [← h1, ← h2, heq]
    exact Finset.coe_injective hset
  · intro T hT
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hT
    have hcardT : T.edgeFinset.card = Fintype.card {v : V // v ≠ r} := by
      have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp hT.2).2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      have h2 : Fintype.card T.edgeSet = T.edgeFinset.card := by
        simp [SimpleGraph.edgeFinset]
      have h3 : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    refine ⟨⟨T.edgeFinset, hcardT⟩, ?_, ?_⟩
    · simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcoe : (T.edgeFinset : Set (Sym2 V)) = T.edgeSet := by simp [SimpleGraph.edgeFinset]
      rw [hcoe, SimpleGraph.fromEdgeSet_edgeSet]
      exact ⟨SimpleGraph.edgeSet_subset_edgeSet.mpr hT.1, hT.2⟩
    · have hcoe : (T.edgeFinset : Set (Sym2 V)) = T.edgeSet := by simp [SimpleGraph.edgeFinset]
      rw [hcoe, SimpleGraph.fromEdgeSet_edgeSet]

end UniformForests
