module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
public import Solution.Defs

@[expose] public section

open SimpleGraph Finset

namespace UniformForests
/-! ### Part 1: Prüfer bijection, Cayley's formula, and degree-squared sums -/

section Prufer

/-- A simple graph on `ℕ` supported on `s : Finset ℕ` whose induced graph on `s` is a tree. -/
private def IsTreeOn (s : Finset ℕ) (T : SimpleGraph ℕ) : Prop :=
  (∀ u v, T.Adj u v → u ∈ s ∧ v ∈ s) ∧ (T.induce (s : Set ℕ)).IsTree

private noncomputable def degOn (s : Finset ℕ) (T : SimpleGraph ℕ) (u : ℕ) : ℕ :=
  by classical exact (s.filter (T.Adj u)).card

private lemma degOn_eq_induce_degree {s : Finset ℕ} {T : SimpleGraph ℕ}
    {u : ℕ} (hu : u ∈ s) :
    degOn s T u = by
      classical exact (T.induce (s : Set ℕ)).degree ⟨u, hu⟩ := by
  classical
  unfold degOn
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact Set.mem_toFinset.mpr hv.2
  · intro v₁ _ v₂ _ h
    exact congrArg Subtype.val h
  · intro ⟨v, hv⟩ hmem
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj] at hmem
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hmem⟩, rfl⟩

private lemma exists_leaf_of_isTreeOn {s : Finset ℕ} {T : SimpleGraph ℕ}
    (hT : IsTreeOn s T) (hcard : 2 ≤ s.card) :
    ∃ u ∈ s, degOn s T u = 1 := by
  classical
  have : Nontrivial (s : Set ℕ) := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    simpa using (show 1 < s.card by omega)
  obtain ⟨⟨u, hu⟩, hdeg⟩ := hT.2.exists_vert_degree_one_of_nontrivial
  refine ⟨u, hu, ?_⟩
  rw [degOn_eq_induce_degree hu]
  exact hdeg

private lemma degOn_eq_one_iff {s : Finset ℕ} {T : SimpleGraph ℕ} {u : ℕ} :
    degOn s T u = 1 ↔ ∃! w, w ∈ s ∧ T.Adj u w := by
  classical
  unfold degOn
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ s.filter (T.Adj u) := hw ▸ Finset.mem_singleton_self w
      exact Finset.mem_filter.mp this
    · intro y hy
      have : y ∈ s.filter (T.Adj u) := Finset.mem_filter.mpr hy
      rw [hw, Finset.mem_singleton] at this
      exact this
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy => huniq y hy, fun hy => hy ▸ hw⟩

private lemma isTreeOn_erase_leaf {s : Finset ℕ} {T : SimpleGraph ℕ}
    (hT : IsTreeOn s T) {u w : ℕ} (hu : u ∈ s) (hw : w ∈ s)
    (hdeg : degOn s T u = 1) (hadj : T.Adj u w) :
    IsTreeOn (s.erase u) (T.deleteEdges {s(u, w)}) := by
  classical
  have huw : u ≠ w := hadj.ne
  have huniq : ∀ x ∈ s, T.Adj u x → x = w := by
    have ⟨w', hw', h⟩ := degOn_eq_one_iff.mp hdeg
    have hww' : w = w' := h w ⟨hw, hadj⟩
    intro x hx hux
    exact (h x ⟨hx, hux⟩).trans hww'.symm
  have hsupp' : ∀ a b, (T.deleteEdges {s(u, w)}).Adj a b → a ∈ s.erase u ∧ b ∈ s.erase u := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj] at hab
    have ⟨ha, hb⟩ := hT.1 a b hab.1
    refine ⟨Finset.mem_erase.mpr ⟨?_, ha⟩, Finset.mem_erase.mpr ⟨?_, hb⟩⟩
    · rintro rfl
      have hbw := huniq b hb hab.1
      subst hbw
      exact hab.2 (Set.mem_singleton _)
    · rintro rfl
      have haw := huniq a ha hab.1.symm
      subst haw
      exact hab.2 (by rw [Sym2.eq_swap]; exact Set.mem_singleton _)
  refine ⟨hsupp', ?_⟩
  set G := T.induce (s : Set ℕ)
  set G' := (T.deleteEdges {s(u, w)}).induce ((s.erase u : Finset ℕ) : Set ℕ)
  have hne : Nonempty ((s.erase u : Finset ℕ) : Set ℕ) :=
    ⟨⟨w, Finset.mem_erase.mpr ⟨huw.symm, hw⟩⟩⟩
  -- G' is acyclic because it embeds into the acyclic graph G
  have hacyc : G'.IsAcyclic := by
    let f : G' →g G :=
      { toFun := fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩
        map_rel' := fun {a b} hab => (SimpleGraph.deleteEdges_adj.mp hab).1 }
    have hf_inj : Function.Injective f := fun a b h =>
      Subtype.ext (by simpa [f] using congrArg Subtype.val h)
    intro v c hc
    exact hT.2.isAcyclic (c.map f) (hc.map hf_inj)
  -- G' is connected: any walk in G between vertices in s.erase u cannot visit u (as u has deg 1)
  have hconn : G'.Connected := by
    refine SimpleGraph.Connected.mk (fun a b => ?_)
    have hreach : G.Reachable ⟨a.1, Finset.mem_of_mem_erase a.2⟩ ⟨b.1, Finset.mem_of_mem_erase b.2⟩ :=
      hT.2.1 ⟨a.1, Finset.mem_of_mem_erase a.2⟩ ⟨b.1, Finset.mem_of_mem_erase b.2⟩
    obtain ⟨p⟩ := hreach
    set q := p.bypass
    have hq_path : q.IsPath := p.bypass_isPath
    have hu_not_mem : (⟨u, hu⟩ : (s : Set ℕ)) ∉ q.support := by
      intro hmem
      have hne_a : (⟨u, hu⟩ : (s : Set ℕ)) ≠ ⟨a.1, Finset.mem_of_mem_erase a.2⟩ := by
        intro h; exact (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h).symm
      have hne_b : (⟨u, hu⟩ : (s : Set ℕ)) ≠ ⟨b.1, Finset.mem_of_mem_erase b.2⟩ := by
        intro h; exact (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h).symm
      -- Any interior vertex of a path has at least 2 distinct neighbors on the path
      have hge2 : 2 ≤ G.degree ⟨u, hu⟩ := by
        have hlen := hq_path.support_nodup
        set q₁ := q.takeUntil ⟨u, hu⟩ hmem
        set q₂ := q.dropUntil ⟨u, hu⟩ hmem
        have hcat : q₁.append q₂ = q := SimpleGraph.Walk.take_spec q hmem
        have hnodup : (q₁.support ++ q₂.support.tail).Nodup := by
          rw [← SimpleGraph.Walk.support_append, hcat]
          exact hlen
        rw [List.nodup_append] at hnodup
        have hwalk_step : ∀ {x y : (s : Set ℕ)} (r : G.Walk x y), x ≠ y →
            ∃ v, G.Adj x v ∧ v ∈ r.support.tail := by
          intro x y r hxy
          cases r with
          | nil => exact absurd rfl hxy
          | @cons _ v _ hadj rest =>
            exact ⟨v, hadj, by simp [SimpleGraph.Walk.start_mem_support]⟩
        obtain ⟨v₁, hadj1, hmem1_rev⟩ := hwalk_step q₁.reverse hne_a
        have hmem1 : v₁ ∈ q₁.support := by
          have : v₁ ∈ q₁.reverse.support := List.mem_of_mem_tail hmem1_rev
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        obtain ⟨v₂, hadj2, hmem2⟩ := hwalk_step q₂ hne_b
        have hne_nb : v₁ ≠ v₂ := fun heq => hnodup.2.2 v₁ hmem1 v₂ hmem2 heq
        have hsub : ({v₁, v₂} : Finset (s : Set ℕ)) ⊆ G.neighborFinset ⟨u, hu⟩ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl <;> assumption
        have hc2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne_nb] at hc2
        exact hc2
      rw [← degOn_eq_induce_degree hu] at hge2
      omega
    -- Lift q to G'
    suffices ∀ {x y : (s : Set ℕ)} (r : G.Walk x y), (⟨u, hu⟩ : (s : Set ℕ)) ∉ r.support →
        ∀ (hx : x.1 ∈ s.erase u) (hy : y.1 ∈ s.erase u), G'.Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ by
      exact this q hu_not_mem a.2 b.2
    intro x y r hr hx hy
    induction r with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x₁ x₂ x₃ hstep rest ih =>
      have hx₂_ne : x₂.1 ≠ u := by
        intro h
        apply hr
        have : x₂ = ⟨u, hu⟩ := Subtype.ext h
        rw [← this]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
      have hx₂_mem : x₂.1 ∈ s.erase u := Finset.mem_erase.mpr ⟨hx₂_ne, x₂.2⟩
      have hstep' : G'.Adj ⟨x₁.1, hx⟩ ⟨x₂.1, hx₂_mem⟩ := by
        simp only [G', SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hstep, ?_⟩
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (Finset.mem_erase.mp hx).1 h1
        · exact hx₂_ne h2
      have hrest : (⟨u, hu⟩ : (s : Set ℕ)) ∉ rest.support := by
        intro h; exact hr (List.mem_cons_of_mem _ h)
      exact (SimpleGraph.Adj.reachable hstep').trans (ih hrest hx₂_mem hy)
  exact ⟨hconn, hacyc⟩

private lemma isTreeOn_add_leaf {s : Finset ℕ} {T : SimpleGraph ℕ}
    (hT : IsTreeOn s T) {u w : ℕ} (hu : u ∉ s) (hw : w ∈ s) :
    IsTreeOn (insert u s) (T ⊔ SimpleGraph.fromEdgeSet {s(u, w)}) := by
  classical
  have huw : u ≠ w := fun h => hu (h ▸ hw)
  set T' := T ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
  have hsupp' : ∀ a b, T'.Adj a b → a ∈ insert u s ∧ b ∈ insert u s := by
    intro a b hab
    rcases hab with h1 | h2
    · have ⟨ha, hb⟩ := hT.1 a b h1
      exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
    · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
      rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hw⟩
      · exact ⟨Finset.mem_insert_of_mem hw, Finset.mem_insert_self _ _⟩
  refine ⟨hsupp', ?_⟩
  set G := T.induce (s : Set ℕ)
  set G' := T'.induce ((insert u s : Finset ℕ) : Set ℕ)
  -- First show G' is connected
  have hconn : G'.Connected := by
    have : Nonempty ((insert u s : Finset ℕ) : Set ℕ) := ⟨⟨u, Finset.mem_insert_self u s⟩⟩
    have hlift : ∀ {a b : (s : Set ℕ)}, G.Reachable a b →
        G'.Reachable ⟨a.1, Finset.mem_insert_of_mem a.2⟩ ⟨b.1, Finset.mem_insert_of_mem b.2⟩ := by
      intro a b hab
      obtain ⟨p⟩ := hab
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hstep _ ih =>
        exact (SimpleGraph.Adj.reachable (Or.inl hstep)).trans ih
    have huw_adj : G'.Adj ⟨u, Finset.mem_insert_self u s⟩ ⟨w, Finset.mem_insert_of_mem hw⟩ := by
      refine Or.inr ?_
      simp [SimpleGraph.fromEdgeSet_adj, huw]
    have hto_w : ∀ a : ((insert u s : Finset ℕ) : Set ℕ),
        G'.Reachable a ⟨w, Finset.mem_insert_of_mem hw⟩ := by
      intro a
      rcases Finset.mem_insert.mp a.2 with ha | ha
      · have : a = ⟨u, Finset.mem_insert_self u s⟩ := Subtype.ext ha
        rw [this]
        exact huw_adj.reachable
      · exact hlift (hT.2.1 ⟨a.1, ha⟩ ⟨w, hw⟩)
    refine SimpleGraph.Connected.mk (fun a b => (hto_w a).trans (hto_w b).symm)
  -- Use IsTree ↔ Connected ∧ card_edgeSet + 1 = card V
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hG_edges : Nat.card G.edgeSet + 1 = Nat.card (s : Set ℕ) :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hT.2).2
  have hcard_V : Nat.card ((insert u s : Finset ℕ) : Set ℕ) = Nat.card (s : Set ℕ) + 1 := by
    simp [Finset.card_insert_of_notMem hu]
  -- Edge set of G' has cardinality |E(G)| + 1
  have hcard_E : Nat.card G'.edgeSet = Nat.card G.edgeSet + 1 := by
    let e₀ : Sym2 ((insert u s : Finset ℕ) : Set ℕ) :=
      s(⟨u, Finset.mem_insert_self u s⟩, ⟨w, Finset.mem_insert_of_mem hw⟩)
    let ι : ↥(s : Set ℕ) → ↥((insert u s : Finset ℕ) : Set ℕ) :=
      fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
    have hι_inj : Function.Injective ι := fun a b h =>
      Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
    have hE_eq : G'.edgeSet = insert e₀ (Sym2.map ι '' G.edgeSet) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet]
        constructor
        · intro hab
          rcases hab with h1 | h2
          · exact Set.mem_insert_of_mem _ ⟨s(⟨a.1, (hT.1 a.1 b.1 h1).1⟩, ⟨b.1, (hT.1 a.1 b.1 h1).2⟩), h1, rfl⟩
          · refine Set.mem_insert_iff.mpr (Or.inl ?_)
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
            simp only [e₀, Sym2.eq_iff]
            rcases h2.1 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · left; exact ⟨Subtype.ext h1, Subtype.ext h2'⟩
            · right; exact ⟨Subtype.ext h1, Subtype.ext h2'⟩
        · rintro (heq | ⟨e', he', heq⟩)
          · simp only [e₀, Sym2.eq_iff] at heq
            refine Or.inr ?_
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl ⟨rfl, rfl⟩, huw⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, huw.symm⟩
          · induction e' using Sym2.ind with
            | _ x y =>
              change s(ι x, ι y) = s(a, b) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl he'
              · exact Or.inl he'.symm
    have he₀_not : e₀ ∉ Sym2.map ι '' G.edgeSet := by
      rintro ⟨e', _, heq⟩
      induction e' using Sym2.ind with
      | _ x y =>
        change s(ι x, ι y) = e₀ at heq
        simp only [e₀, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hx : x.1 = u := congrArg Subtype.val h1
          exact hu (hx ▸ x.2)
        · have hy : y.1 = u := congrArg Subtype.val h2
          exact hu (hy ▸ y.2)
    rw [hE_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem he₀_not (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective hι_inj), ← Nat.card_coe_set_eq]
  omega

private lemma isTreeOn_singleton (b : ℕ) : IsTreeOn ({b} : Finset ℕ) ⊥ := by
  classical
  refine ⟨by intro u v h; exact False.elim h, ?_⟩
  have : Nonempty (({b} : Finset ℕ) : Set ℕ) := ⟨⟨b, Finset.mem_singleton_self b⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk (fun x y => ?_), ?_⟩
  · have hx : x.1 = b := Finset.mem_singleton.mp x.2
    have hy : y.1 = b := Finset.mem_singleton.mp y.2
    have : x = y := Subtype.ext (hx.trans hy.symm)
    rw [this]
  · have hE : ((⊥ : SimpleGraph ℕ).induce (({b} : Finset ℕ) : Set ℕ)).edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ x y => simp
    rw [hE]
    simp

private lemma isTreeOn_two_iff {s : Finset ℕ} {a b : ℕ} (hab : a ≠ b) (hs : s = {a, b})
    (T : SimpleGraph ℕ) :
    IsTreeOn s T ↔ T = SimpleGraph.fromEdgeSet {s(a, b)} := by
  classical
  constructor
  · rintro ⟨hsupp, htree⟩
    have ha : a ∈ s := by simp [hs]
    have hb : b ∈ s := by simp [hs]
    have hadj_ab : T.Adj a b := by
      obtain ⟨p⟩ := htree.1 ⟨a, ha⟩ ⟨b, hb⟩
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ v _ hadj _ =>
        have hv : v.1 ∈ ({a, b} : Finset ℕ) := hs ▸ v.2
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv
        · exact absurd (Subtype.ext hv) hadj.ne.symm
        · rw [← hv]; exact hadj
    ext x y
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro hxy
      have ⟨hx, hy⟩ := hsupp x y hxy
      rw [hs, Finset.mem_insert, Finset.mem_singleton] at hx hy
      refine ⟨?_, hxy.ne⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.ne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hxy.ne
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · exact hadj_ab
      · exact hadj_ab.symm
  · rintro rfl
    have h2 := isTreeOn_add_leaf (isTreeOn_singleton b) (u := a) (w := b)
      (by simp [hab]) (Finset.mem_singleton_self b)
    simpa [hs] using h2

private lemma degOn_add_leaf {s : Finset ℕ} {T : SimpleGraph ℕ}
    (hsupp : ∀ x y, T.Adj x y → x ∈ s ∧ y ∈ s) {u w : ℕ} (hu : u ∉ s) (hw : w ∈ s) :
    let T' := T ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
    degOn (insert u s) T' u = 1 ∧
    degOn (insert u s) T' w = degOn s T w + 1 ∧
    ∀ v ∈ s, v ≠ w → degOn (insert u s) T' v = degOn s T v := by
  classical
  have huw : u ≠ w := fun h => hu (h ▸ hw)
  intro T'
  have hT'_adj : ∀ x y, T'.Adj x y ↔ T.Adj x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
    intro x y
    simp only [T', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huw⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huw.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold degOn
    have heq : (insert u s).filter (T'.Adj u) = {w} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hT'_adj]
      constructor
      · rintro ⟨_, h1 | ⟨_, rfl⟩ | ⟨h2, _⟩⟩
        · exact absurd (hsupp u x h1).1 hu
        · rfl
        · exact absurd h2 huw
      · rintro rfl
        exact ⟨Or.inr hw, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
    have hcard := congrArg Finset.card heq
    rw [Finset.card_singleton] at hcard
    convert hcard
  · unfold degOn
    have heq : (insert u s).filter (T'.Adj w) = insert u (s.filter (T.Adj w)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, hT'_adj]
      constructor
      · rintro ⟨hx, h1 | ⟨h2, _⟩ | ⟨_, rfl⟩⟩
        · exact Or.inr ⟨(hsupp w x h1).2, h1⟩
        · exact absurd h2.symm huw
        · exact Or.inl rfl
      · rintro (rfl | ⟨hx, h1⟩)
        · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩
        · exact ⟨Or.inr hx, Or.inl h1⟩
    have hu_not : u ∉ s.filter (T.Adj w) := fun h => hu (Finset.mem_filter.mp h).1
    have hcard := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hu_not] at hcard
    convert hcard
  · intro v hv hvw
    have hvu : v ≠ u := fun h => hu (h ▸ hv)
    unfold degOn
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, hT'_adj]
    constructor
    · rintro ⟨hx, h1 | ⟨h2, _⟩ | ⟨h2, _⟩⟩
      · exact ⟨(hsupp v x h1).2, h1⟩
      · exact absurd h2 hvu
      · exact absurd h2 hvw
    · rintro ⟨hx, h1⟩
      exact ⟨Or.inr hx, Or.inl h1⟩

private lemma degOn_pos_of_isTreeOn {s : Finset ℕ} {T : SimpleGraph ℕ}
    (hT : IsTreeOn s T) (hcard : 2 ≤ s.card) {v : ℕ} (hv : v ∈ s) :
    1 ≤ degOn s T v := by
  classical
  have hne : (s.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  obtain ⟨w, hw_erase⟩ := hne
  have ⟨hwv, hw⟩ := Finset.mem_erase.mp hw_erase
  obtain ⟨p⟩ := hT.2.1 ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => exact absurd rfl hwv.symm
  | @cons _ z _ hadj _ =>
    have hz : z.1 ∈ s.filter (T.Adj v) := Finset.mem_filter.mpr ⟨z.2, hadj⟩
    exact Finset.card_pos.mpr ⟨z.1, hz⟩

private lemma deleteEdges_add_leaf_cancel {s : Finset ℕ} {T : SimpleGraph ℕ}
    (hsupp : ∀ x y, T.Adj x y → x ∈ s ∧ y ∈ s) {u w : ℕ} (hu : u ∉ s) :
    (T ⊔ SimpleGraph.fromEdgeSet {s(u, w)}).deleteEdges {s(u, w)} = T := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1 | ⟨h2, _⟩, hne⟩
    · exact h1
    · exact absurd h2 hne
  · intro h
    refine ⟨Or.inl h, ?_⟩
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hu (hsupp _ _ h).1
    · exact hu (hsupp _ _ h).2

private lemma add_leaf_deleteEdges_cancel {T : SimpleGraph ℕ} {u w : ℕ} (hadj : T.Adj u w) :
    T.deleteEdges {s(u, w)} ⊔ SimpleGraph.fromEdgeSet {s(u, w)} = T := by
  ext x y
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨heq, _⟩)
    · exact h
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  · intro h
    by_cases heq : s(x, y) = s(u, w)
    · exact Or.inr ⟨heq, h.ne⟩
    · exact Or.inl ⟨h, heq⟩

private noncomputable def pruferDecode : Finset ℕ → List ℕ → SimpleGraph ℕ
  | s, [] =>
      by classical
      exact if h : s.Nonempty then SimpleGraph.fromEdgeSet {s(s.min' h, s.max' h)} else ⊥
  | s, w :: rest =>
      by classical
      let avail := s.filter (fun x => x ∉ w :: rest)
      exact if h : avail.Nonempty then
        let u := avail.min' h
        pruferDecode (s.erase u) rest ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
      else ⊥

private noncomputable def pruferEncode (s : Finset ℕ) (T : SimpleGraph ℕ) : List ℕ :=
  by classical
  exact if hcard : 3 ≤ s.card then
    let leaves := s.filter (fun u => degOn s T u = 1)
    if hl : leaves.Nonempty then
      let u := leaves.min' hl
      let nbs := s.filter (T.Adj u)
      if hn : nbs.Nonempty then
        let w := nbs.min' hn
        have hlt : (s.erase u).card < s.card :=
          Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem leaves hl)).1
        w :: pruferEncode (s.erase u) (T.deleteEdges {s(u, w)})
      else []
    else []
  else []
termination_by s.card

private lemma pruferDecode_spec : ∀ (code : List ℕ) (s : Finset ℕ),
    code.length + 2 = s.card → (∀ x ∈ code, x ∈ s) →
    IsTreeOn s (pruferDecode s code) ∧
    (∀ v ∈ s, degOn s (pruferDecode s code) v = 1 + code.count v) ∧
    pruferEncode s (pruferDecode s code) = code := by
  classical
  intro code
  induction code with
  | nil =>
    intro s hlen _
    have hcard : s.card = 2 := by simpa using hlen.symm
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set a := s.min' hne
    set b := s.max' hne
    have hab : a ≠ b := by
      intro heq
      have hsub : s ⊆ {a} := by
        intro x hx
        have h1 : a ≤ x := Finset.min'_le s x hx
        have h2 : x ≤ b := Finset.le_max' s x hx
        rw [Finset.mem_singleton]; omega
      have := Finset.card_le_card hsub
      simp at this; omega
    have hs_eq : s = {a, b} := by
      have hsub : ({a, b} : Finset ℕ) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.min'_mem s hne
        · exact Finset.max'_mem s hne
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hcard])).symm
    have hdec : pruferDecode s [] = SimpleGraph.fromEdgeSet {s(a, b)} := by
      simp [pruferDecode, hne, a, b]
    rw [hdec]
    refine ⟨(isTreeOn_two_iff hab hs_eq _).mpr rfl, ?_, ?_⟩
    · intro v hv
      rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hv
      have hdeg := degOn_add_leaf (s := {b}) (T := ⊥) (by intro x y h; exact False.elim h)
        (u := a) (w := b) (by simp [hab]) (Finset.mem_singleton_self b)
      have hbot : degOn {b} ⊥ b = 0 := by simp [degOn]
      have hpair : insert a ({b} : Finset ℕ) = s := hs_eq.symm
      rcases hv with rfl | rfl
      · simpa [hpair] using hdeg.1
      · simpa [hpair, hbot] using hdeg.2.1
    · unfold pruferEncode
      simp [show ¬ (3 ≤ s.card) by omega]
  | cons w rest ih =>
    intro s hlen hmem
    have hcard3 : 3 ≤ s.card := by simp at hlen; omega
    set avail := s.filter (fun x => x ∉ w :: rest)
    have havail_ne : avail.Nonempty := by
      have hle : (s \ (w :: rest).toFinset).card ≥ 2 := by
        have h1 : (w :: rest).toFinset.card ≤ (w :: rest).length := List.toFinset_card_le _
        have h2 := Finset.le_card_sdiff (w :: rest).toFinset s
        omega
      have hsub : s \ (w :: rest).toFinset ⊆ avail := by
        intro x hx
        rw [Finset.mem_sdiff, List.mem_toFinset] at hx
        exact Finset.mem_filter.mpr hx
      exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) (Finset.card_le_card hsub))
    set u := avail.min' havail_ne
    have hu_mem : u ∈ avail := Finset.min'_mem avail havail_ne
    have hu_s : u ∈ s := (Finset.mem_filter.mp hu_mem).1
    have hu_not_code : u ∉ w :: rest := (Finset.mem_filter.mp hu_mem).2
    have huw : u ≠ w := fun h => hu_not_code (h ▸ List.mem_cons_self ..)
    have hu_not_rest : u ∉ rest := fun h => hu_not_code (List.mem_cons_of_mem _ h)
    have hw_erase : w ∈ s.erase u :=
      Finset.mem_erase.mpr ⟨huw.symm, hmem w (List.mem_cons_self ..)⟩
    have hrest_mem : ∀ x ∈ rest, x ∈ s.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hu_not_rest (h ▸ hx), hmem x (List.mem_cons_of_mem _ hx)⟩
    have hlen' : rest.length + 2 = (s.erase u).card := by
      rw [Finset.card_erase_of_mem hu_s]; simp at hlen; omega
    obtain ⟨hT0, hdeg0, henc0⟩ := ih (s.erase u) hlen' hrest_mem
    set T₀ := pruferDecode (s.erase u) rest
    have hdec : pruferDecode s (w :: rest) = T₀ ⊔ SimpleGraph.fromEdgeSet {s(u, w)} := by
      unfold pruferDecode
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd havail_ne h
    rw [hdec]
    set T := T₀ ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
    have hins : insert u (s.erase u) = s := Finset.insert_erase hu_s
    have hT : IsTreeOn s T := hins ▸ isTreeOn_add_leaf hT0 (Finset.notMem_erase u s) hw_erase
    have hdeg_add := degOn_add_leaf hT0.1 (Finset.notMem_erase u s) hw_erase
    rw [hins] at hdeg_add
    have hdegT : ∀ v ∈ s, degOn s T v = 1 + (w :: rest).count v := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu
        rw [hdeg_add.1, List.count_eq_zero.mpr hu_not_code]
      · have hv_e : v ∈ s.erase u := Finset.mem_erase.mpr ⟨hvu, hv⟩
        by_cases hvw : v = w
        · subst hvw
          rw [hdeg_add.2.1, hdeg0 v hv_e, List.count_cons_self]; omega
        · rw [hdeg_add.2.2 v hv_e hvw, hdeg0 v hv_e, List.count_cons_of_ne (Ne.symm hvw)]
    refine ⟨hT, hdegT, ?_⟩
    -- Compute pruferEncode s T
    have hleaves_eq : s.filter (fun x => degOn s T x = 1) = avail := by
      ext x
      simp only [Finset.mem_filter, avail]
      refine ⟨fun ⟨hx, hd⟩ => ⟨hx, ?_⟩, fun ⟨hx, hnot⟩ => ⟨hx, ?_⟩⟩
      · rw [hdegT x hx] at hd
        exact List.count_eq_zero.mp (by omega)
      · rw [hdegT x hx, List.count_eq_zero.mpr hnot]
    have hnbs_eq : s.filter (T.Adj u) = {w} := by
      have hu_deg1 : degOn s T u = 1 := hdeg_add.1
      obtain ⟨w', ⟨hw's, huw'⟩, huniq⟩ := degOn_eq_one_iff.mp hu_deg1
      have hadj_uw : T.Adj u w := by
        refine Or.inr ?_
        simp [SimpleGraph.fromEdgeSet_adj, huw]
      have hww' : w = w' := huniq w ⟨hmem w (List.mem_cons_self ..), hadj_uw⟩
      subst hww'
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hx => huniq x hx, fun hx => hx ▸ ⟨hmem w (List.mem_cons_self ..), hadj_uw⟩⟩
    have hdel : T.deleteEdges {s(u, w)} = T₀ :=
      deleteEdges_add_leaf_cancel hT0.1 (Finset.notMem_erase u s)
    rw [pruferEncode]
    simp only [hcard3, ↓reduceDIte]
    have hl : (s.filter (fun x => degOn s T x = 1)).Nonempty := hleaves_eq ▸ havail_ne
    simp only [hl, ↓reduceDIte]
    have hmin_u : (s.filter (fun x => degOn s T x = 1)).min' hl = u := by
      congr 1
    simp only [hmin_u]
    have hn : (s.filter (T.Adj u)).Nonempty := by rw [hnbs_eq]; exact Finset.singleton_nonempty w
    simp only [hn, ↓reduceDIte]
    have hmin_w : (s.filter (T.Adj u)).min' hn = w := by
      simp [hnbs_eq]
    simp only [hmin_w, hdel, henc0]

private lemma pruferEncode_spec : ∀ (n : ℕ) (s : Finset ℕ) (T : SimpleGraph ℕ),
    s.card = n → 2 ≤ n → IsTreeOn s T →
    (pruferEncode s T).length + 2 = n ∧
    (∀ x ∈ pruferEncode s T, x ∈ s) ∧
    pruferDecode s (pruferEncode s T) = T := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s T hcard hn hT
    by_cases h2 : n = 2
    · subst h2
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      set a := s.min' hne
      set b := s.max' hne
      have hab : a ≠ b := by
        intro heq
        have hsub : s ⊆ {a} := by
          intro x hx
          have h1 : a ≤ x := Finset.min'_le s x hx
          have h2' : x ≤ b := Finset.le_max' s x hx
          rw [Finset.mem_singleton]; omega
        have := Finset.card_le_card hsub
        simp at this; omega
      have hs_eq : s = {a, b} := by
        have hsub : ({a, b} : Finset ℕ) ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.min'_mem s hne
          · exact Finset.max'_mem s hne
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hcard])).symm
      have henc : pruferEncode s T = [] := by
        unfold pruferEncode; simp [show ¬ (3 ≤ s.card) by omega]
      rw [henc]
      refine ⟨by simp, by simp, ?_⟩
      simp only [pruferDecode, hne, ↓reduceDIte]
      exact ((isTreeOn_two_iff hab hs_eq T).mp hT).symm
    · have hcard3 : 3 ≤ s.card := by omega
      obtain ⟨u₀, hu₀, hdeg₀⟩ := exists_leaf_of_isTreeOn hT (by omega)
      set leaves := s.filter (fun x => degOn s T x = 1)
      have hl : leaves.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hdeg₀⟩⟩
      set u := leaves.min' hl
      have hu_mem : u ∈ leaves := Finset.min'_mem leaves hl
      have hu_s : u ∈ s := (Finset.mem_filter.mp hu_mem).1
      have hu_deg : degOn s T u = 1 := (Finset.mem_filter.mp hu_mem).2
      set nbs := s.filter (T.Adj u)
      have hnbs : nbs.Nonempty := Finset.card_pos.mp (by rw [← degOn]; omega)
      set w := nbs.min' hnbs
      have hw_mem : w ∈ nbs := Finset.min'_mem nbs hnbs
      have hw_s : w ∈ s := (Finset.mem_filter.mp hw_mem).1
      have huw_adj : T.Adj u w := (Finset.mem_filter.mp hw_mem).2
      set T₀ := T.deleteEdges {s(u, w)}
      have hT₀ : IsTreeOn (s.erase u) T₀ := isTreeOn_erase_leaf hT hu_s hw_s hu_deg huw_adj
      have hcard' : (s.erase u).card = n - 1 := by rw [Finset.card_erase_of_mem hu_s, hcard]
      obtain ⟨hlen', hmem', hdec'⟩ := ih (n - 1) (by omega) (s.erase u) T₀ hcard' (by omega) hT₀
      set rest := pruferEncode (s.erase u) T₀
      have henc : pruferEncode s T = w :: rest := by
        rw [pruferEncode]
        simp only [hcard3, ↓reduceDIte, hl, hnbs, leaves, u, nbs, w, T₀, rest]
      rw [henc]
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hw_s
        · exact Finset.mem_of_mem_erase (hmem' x hx')
      · -- Show pruferDecode s (w :: rest) = T
        have hspec0 := pruferDecode_spec rest (s.erase u) (by omega) hmem'
        rw [hdec'] at hspec0
        have hdeg0 : ∀ v ∈ s.erase u, degOn (s.erase u) T₀ v = 1 + rest.count v := hspec0.2.1
        have hT_eq : T₀ ⊔ SimpleGraph.fromEdgeSet {s(u, w)} = T := add_leaf_deleteEdges_cancel huw_adj
        have hins : insert u (s.erase u) = s := Finset.insert_erase hu_s
        have hw_e : w ∈ s.erase u := Finset.mem_erase.mpr ⟨huw_adj.ne.symm, hw_s⟩
        have hdeg_add := degOn_add_leaf hT₀.1 (Finset.notMem_erase u s) hw_e
        rw [hins, hT_eq] at hdeg_add
        -- Show avail = leaves
        have havail_eq : s.filter (fun x => x ∉ w :: rest) = leaves := by
          ext x
          simp only [Finset.mem_filter, leaves]
          refine ⟨fun ⟨hx, hnot⟩ => ⟨hx, ?_⟩, fun ⟨hx, hd⟩ => ⟨hx, ?_⟩⟩
          · by_cases hxu : x = u
            · subst hxu; exact hu_deg
            · have hx_e : x ∈ s.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
              have hxw : x ≠ w := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hx_not_rest : x ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
              rw [hdeg_add.2.2 x hx_e hxw, hdeg0 x hx_e, List.count_eq_zero.mpr hx_not_rest]
          · by_cases hxu : x = u
            · subst hxu
              intro hmem_wr
              rcases List.mem_cons.mp hmem_wr with heq | hmem_r
              · exact huw_adj.ne heq
              · exact Finset.notMem_erase u s (hmem' u hmem_r)
            · have hx_e : x ∈ s.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
              have hxw : x ≠ w := by
                rintro rfl
                have hpos := degOn_pos_of_isTreeOn hT₀ (by omega) hw_e
                rw [hdeg_add.2.1] at hd; omega
              have hcnt : rest.count x = 0 := by
                rw [hdeg_add.2.2 x hx_e hxw, hdeg0 x hx_e] at hd; omega
              intro hmem_wr
              rcases List.mem_cons.mp hmem_wr with heq | hmem_r
              · exact hxw heq
              · exact List.count_eq_zero.mp hcnt hmem_r
        have havail_ne : (s.filter (fun x => x ∉ w :: rest)).Nonempty := havail_eq ▸ hl
        simp only [pruferDecode, havail_ne, ↓reduceDIte]
        have hmin_eq : (s.filter (fun x => x ∉ w :: rest)).min' havail_ne = u := by
          congr 1
        rw [hmin_eq, hdec', hT_eq]

private noncomputable def treesFin (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  by classical exact Finset.univ.filter SimpleGraph.IsTree

private def embedGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph ℕ where
  Adj a b := ∃ (ha : a < n) (hb : b < n), G.Adj ⟨a, ha⟩ ⟨b, hb⟩
  symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩

private lemma isTreeOn_embedGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsTreeOn (Finset.range n) (embedGraph G) ↔ G.IsTree := by
  classical
  have hsupp : ∀ a b, (embedGraph G).Adj a b → a ∈ Finset.range n ∧ b ∈ Finset.range n := by
    intro a b ⟨ha, hb, _⟩
    exact ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩
  let e : ((Finset.range n : Finset ℕ) : Set ℕ) ≃ Fin n :=
    { toFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let iso : ((embedGraph G).induce ((Finset.range n : Finset ℕ) : Set ℕ)) ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.induce_adj, embedGraph, e, Equiv.coe_fn_mk]
        exact ⟨fun h => ⟨Finset.mem_range.mp x.2, Finset.mem_range.mp y.2, h⟩,
          fun ⟨_, _, h⟩ => h⟩ }
  constructor
  · intro h
    exact iso.isTree_iff.mp h.2
  · intro h
    exact ⟨hsupp, iso.isTree_iff.mpr h⟩

private lemma degOn_embedGraph {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    degOn (Finset.range n) (embedGraph G) i.1 = by classical exact G.degree i := by
  classical
  unfold degOn
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  refine Finset.card_bij (fun v hv => ⟨v, Finset.mem_range.mp (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
  · intro v hv
    obtain ⟨_, _, _, hadj⟩ := Finset.mem_filter.mp hv
    exact Set.mem_toFinset.mpr hadj
  · intro v₁ _ v₂ _ h
    exact congrArg Fin.val h
  · intro j hj
    have hadj : G.Adj i j := Set.mem_toFinset.mp hj
    exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, i.2, j.2, hadj⟩, rfl⟩

private def unembedGraph (n : ℕ) (T : SimpleGraph ℕ) : SimpleGraph (Fin n) where
  Adj i j := T.Adj i.1 j.1
  symm := ⟨fun _ _ h => T.symm.symm _ _ h⟩
  loopless := ⟨fun i h => T.loopless.irrefl i.1 h⟩

private lemma unembedGraph_embedGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    unembedGraph n (embedGraph G) = G := by
  ext i j
  simp only [unembedGraph, embedGraph]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i.2, j.2, h⟩⟩

private lemma embedGraph_unembedGraph {n : ℕ} {T : SimpleGraph ℕ}
    (hsupp : ∀ a b, T.Adj a b → a ∈ Finset.range n ∧ b ∈ Finset.range n) :
    embedGraph (unembedGraph n T) = T := by
  ext a b
  simp only [embedGraph, unembedGraph]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h =>
    ⟨Finset.mem_range.mp (hsupp a b h).1, Finset.mem_range.mp (hsupp a b h).2, h⟩⟩

/-- Bijection between `treesFin n` and `Fin (n - 2) → Fin n` for `n ≥ 2`, preserving degrees. -/
private lemma prufer_equiv_fin {n : ℕ} (hn : 2 ≤ n) :
    ∃ e : (Fin (n - 2) → Fin n) ≃ {T : SimpleGraph (Fin n) // T ∈ treesFin n},
      ∀ (f : Fin (n - 2) → Fin n) (i : Fin n),
        (by classical exact (e f).1.degree i) = 1 + (Finset.univ.filter (fun k => f k = i)).card := by
  classical
  let toList (f : Fin (n - 2) → Fin n) : List ℕ := List.ofFn (fun k => (f k).1)
  have hlen : ∀ f, (toList f).length + 2 = (Finset.range n).card := by
    intro f; simp [toList]; omega
  have hmem : ∀ f, ∀ x ∈ toList f, x ∈ Finset.range n := by
    intro f x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    exact Finset.mem_range.mpr (f k).2
  let fwd (f : Fin (n - 2) → Fin n) : {T : SimpleGraph (Fin n) // T ∈ treesFin n} :=
    ⟨unembedGraph n (pruferDecode (Finset.range n) (toList f)), by
      have hspec := pruferDecode_spec (toList f) (Finset.range n) (hlen f) (hmem f)
      rw [treesFin, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (isTreeOn_embedGraph _).mp ?_⟩
      rw [embedGraph_unembedGraph hspec.1.1]
      exact hspec.1⟩
  let bwd (T : {T : SimpleGraph (Fin n) // T ∈ treesFin n}) : Fin (n - 2) → Fin n :=
    fun k =>
      let code := pruferEncode (Finset.range n) (embedGraph T.1)
      have hT : IsTreeOn (Finset.range n) (embedGraph T.1) :=
        (isTreeOn_embedGraph T.1).mpr (Finset.mem_filter.mp T.2).2
      have hspec := pruferEncode_spec n (Finset.range n) (embedGraph T.1)
        (Finset.card_range n) hn hT
      have hlen_c : code.length + 2 = n := hspec.1
      have hk : k.1 < code.length := by omega
      ⟨code.get ⟨k.1, hk⟩, Finset.mem_range.mp (hspec.2.1 _ (List.get_mem code ⟨k.1, hk⟩))⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro f
    funext k
    have hspec := pruferDecode_spec (toList f) (Finset.range n) (hlen f) (hmem f)
    have hemb : embedGraph (fwd f).1 = pruferDecode (Finset.range n) (toList f) :=
      embedGraph_unembedGraph hspec.1.1
    have hcode : pruferEncode (Finset.range n) (embedGraph (fwd f).1) = toList f := by
      rw [hemb, hspec.2.2]
    apply Fin.ext
    dsimp only [bwd]
    rw [List.get_eq_getElem]
    trans (toList f)[k.1]'(by simp [toList])
    · have hget : (pruferEncode (Finset.range n) (embedGraph (fwd f).1))[k.1]? = (toList f)[k.1]? :=
        congrArg (·[k.1]?) hcode
      rw [List.getElem?_eq_getElem (by rw [hcode]; simp [toList]),
        List.getElem?_eq_getElem (by simp [toList])] at hget
      exact Option.some.inj hget
    · simp [toList]
  have hright : Function.RightInverse bwd fwd := by
    intro T
    apply Subtype.ext
    have hT : IsTreeOn (Finset.range n) (embedGraph T.1) :=
      (isTreeOn_embedGraph T.1).mpr (Finset.mem_filter.mp T.2).2
    have hspec := pruferEncode_spec n (Finset.range n) (embedGraph T.1)
      (Finset.card_range n) hn hT
    have hlist : toList (bwd T) = pruferEncode (Finset.range n) (embedGraph T.1) := by
      apply List.ext_getElem
      · simp [toList]; omega
      · intro i hi1 hi2
        simp [toList, bwd]
    simp only [fwd, hlist, hspec.2.2, unembedGraph_embedGraph]
  refine ⟨⟨fwd, bwd, hleft, hright⟩, ?_⟩
  intro f i
  have hspec := pruferDecode_spec (toList f) (Finset.range n) (hlen f) (hmem f)
  have hemb : embedGraph (fwd f).1 = pruferDecode (Finset.range n) (toList f) :=
    embedGraph_unembedGraph hspec.1.1
  have hdeg := degOn_embedGraph (fwd f).1 i
  rw [hemb, hspec.2.1 i.1 (Finset.mem_range.mpr i.2)] at hdeg
  dsimp only [Equiv.coe_fn_mk]
  rw [← hdeg]
  congr 1
  -- (toList f).count i.1 = (univ.filter (fun k => f k = i)).card
  have hcnt : (toList f).count i.1 = (Finset.univ.filter (fun k : Fin (n - 2) => f k = i)).card := by
    rw [List.count_eq_length_filter]
    have h1 : (toList f).filter (· == i.1) =
        ((List.finRange (n - 2)).filter (fun k => decide (f k = i))).map (fun k => (f k).1) := by
      simp only [toList, List.ofFn_eq_map, List.filter_map]
      congr 1
    rw [h1, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (n - 2)).filter _)]
    congr 1
    ext k
    simp
  exact hcnt

/-- Cayley's formula: the number of labeled trees on `Fin n` is `n ^ (n - 2)` for `n ≥ 1`. -/
private lemma card_treesFin {n : ℕ} (hn : 1 ≤ n) : (treesFin n).card = n ^ (n - 2) := by
  classical
  by_cases h1 : n = 1
  · subst h1
    have huniq : treesFin 1 = {⊥} := by
      ext G
      simp only [treesFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hG : G = ⊥ := by
        ext a b
        have : a = b := Subsingleton.elim a b
        subst this
        simp
      subst hG
      refine ⟨fun _ => rfl, fun _ => ?_⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨SimpleGraph.Connected.mk (fun a b => by rw [Subsingleton.elim a b]), ?_⟩
      have hE : (⊥ : SimpleGraph (Fin 1)).edgeSet = ∅ := by
        ext e; induction e using Sym2.ind with | _ x y => simp
      rw [hE]; simp
    rw [huniq, Finset.card_singleton]; rfl
  · obtain ⟨e, _⟩ := prufer_equiv_fin (by omega : 2 ≤ n)
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcard
    exact hcard.symm

/-- Exact sum of squared degrees of vertex `0` over all trees on `Fin n`. -/
private lemma sum_deg_sq_treesFin {n : ℕ} (hn : 1 ≤ n) :
    ((∑ T ∈ treesFin n, (by classical exact (T.degree ⟨0, hn⟩) ^ 2) : ℕ) : ℝ) =
    (n : ℝ) ^ (n - 2) * (5 - 11 / (n : ℝ) + 6 / (n : ℝ) ^ 2) := by
  classical
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h1 : n = 1
  · subst h1
    have hdeg0 : ∀ T : SimpleGraph (Fin 1), T.degree ⟨0, by omega⟩ = 0 := by
      intro T
      rw [SimpleGraph.degree, Finset.card_eq_zero]
      ext x
      have hx : x = ⟨0, by omega⟩ := Subsingleton.elim x _
      subst hx
      simp
    simp; norm_num
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨e, he_deg⟩ := prufer_equiv_fin hn2
    let m := n - 2
    let X (f : Fin m → Fin n) : ℕ := (Finset.univ.filter (fun k : Fin m => f k = ⟨0, hn⟩)).card
    -- Rewrite sum over treesFin n as sum over Fin m → Fin n
    have hsum_eq : ∑ T ∈ treesFin n, (T.degree ⟨0, hn⟩) ^ 2 =
        ∑ f : Fin m → Fin n, (1 + X f) ^ 2 := by
      rw [← Finset.sum_coe_sort (treesFin n)]
      refine (Fintype.sum_equiv e _ _ (fun f => ?_)).symm
      rw [he_deg f ⟨0, hn⟩]
    rw [hsum_eq]
    -- Compute ∑ f, X(f) and ∑ f, X(f)^2 where X(f) = #{k | f k = 0}
    have hX_sum : ∑ f : Fin m → Fin n, (X f : ℝ) = (m : ℝ) * (n : ℝ) ^ m / (n : ℝ) := by
      have h1 : ∀ f, (X f : ℝ) = ∑ k : Fin m, if f k = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
        intro f; simp [X]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hfix : ∀ k : Fin m,
          (∑ f : Fin m → Fin n, if f k = ⟨0, hn⟩ then (1 : ℝ) else 0) = (n : ℝ) ^ m / (n : ℝ) := by
        intro k
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun f : Fin m → Fin n => f k = ⟨0, hn⟩)).card * n = n ^ m := by
          have hbij : (Finset.univ.filter (fun f : Fin m → Fin n => f k = ⟨0, hn⟩)).card =
              Fintype.card ({j : Fin m // j ≠ k} → Fin n) := by
            refine Finset.card_bij
              (fun f _ j => f j.1)
              (fun _ _ => Finset.mem_univ _)
              (fun f₁ hf₁ f₂ hf₂ h => by
                funext j
                by_cases hjk : j = k
                · subst hjk
                  exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
                · exact congrFun h ⟨j, hjk⟩)
              (fun g _ => ⟨fun j => if h : j = k then ⟨0, hn⟩ else g ⟨j, h⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
                by funext ⟨j, hj⟩; simp [hj]⟩)
          rw [hbij, Fintype.card_fun, Fintype.card_fin]
          have hc : Fintype.card {j : Fin m // j ≠ k} = m - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          rw [hc, ← pow_succ]
          have hm1 : 1 ≤ m := Fin.pos k
          congr 1; omega
        have hcardR : ((Finset.univ.filter (fun f : Fin m → Fin n => f k = ⟨0, hn⟩)).card : ℝ) * (n : ℝ) =
            (n : ℝ) ^ m := by exact_mod_cast hcard
        exact eq_div_of_mul_eq hn_pos hcardR
      simp_rw [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hX2_sum : ∑ f : Fin m → Fin n, ((X f : ℝ) ^ 2) =
        (m : ℝ) * (n : ℝ) ^ m / (n : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) ^ m / (n : ℝ) ^ 2 := by
      have h1 : ∀ f, ((X f : ℝ) ^ 2) =
          ∑ k : Fin m, ∑ l : Fin m, if f k = ⟨0, hn⟩ ∧ f l = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
        intro f
        have : (X f : ℝ) = ∑ k : Fin m, if f k = ⟨0, hn⟩ then (1 : ℝ) else 0 := by simp [X]
        rw [sq, this, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        split_ifs <;> simp_all
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin m,
          (∑ f : Fin m → Fin n, ∑ l : Fin m, if f k = ⟨0, hn⟩ ∧ f l = ⟨0, hn⟩ then (1 : ℝ) else 0) =
          (n : ℝ) ^ m / (n : ℝ) + ((m : ℝ) - 1) * (n : ℝ) ^ m / (n : ℝ) ^ 2 := by
        intro k
        rw [Finset.sum_comm]
        have hsplit : ∀ l : Fin m,
            (∑ f : Fin m → Fin n, if f k = ⟨0, hn⟩ ∧ f l = ⟨0, hn⟩ then (1 : ℝ) else 0) =
            if l = k then (n : ℝ) ^ m / (n : ℝ) else (n : ℝ) ^ m / (n : ℝ) ^ 2 := by
          intro l
          split_ifs with hlk
          · subst hlk
            simp only [and_self]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : (Finset.univ.filter (fun f : Fin m → Fin n => f l = ⟨0, hn⟩)).card * n = n ^ m := by
              have hbij : (Finset.univ.filter (fun f : Fin m → Fin n => f l = ⟨0, hn⟩)).card =
                  Fintype.card ({j : Fin m // j ≠ l} → Fin n) := by
                refine Finset.card_bij (fun f _ j => f j.1) (fun _ _ => Finset.mem_univ _)
                  (fun f₁ hf₁ f₂ hf₂ h => by
                    funext j
                    by_cases hjl : j = l
                    · subst hjl; exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
                    · exact congrFun h ⟨j, hjl⟩)
                  (fun g _ => ⟨fun j => if h : j = l then ⟨0, hn⟩ else g ⟨j, h⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
                    by funext ⟨j, hj⟩; simp [hj]⟩)
              rw [hbij, Fintype.card_fun, Fintype.card_fin]
              have hc : Fintype.card {j : Fin m // j ≠ l} = m - 1 := by
                rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
              rw [hc, ← pow_succ]; have := Fin.pos l; congr 1; omega
            exact eq_div_of_mul_eq hn_pos (by exact_mod_cast hcard)
          · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : (Finset.univ.filter (fun f : Fin m → Fin n => f k = ⟨0, hn⟩ ∧ f l = ⟨0, hn⟩)).card * n ^ 2 = n ^ m := by
              have hbij : (Finset.univ.filter (fun f : Fin m → Fin n => f k = ⟨0, hn⟩ ∧ f l = ⟨0, hn⟩)).card =
                  Fintype.card ({j : Fin m // j ≠ k ∧ j ≠ l} → Fin n) := by
                refine Finset.card_bij (fun f _ j => f j.1) (fun _ _ => Finset.mem_univ _)
                  (fun f₁ hf₁ f₂ hf₂ h => by
                    funext j
                    by_cases hjk : j = k
                    · subst hjk; exact (Finset.mem_filter.mp hf₁).2.1.trans (Finset.mem_filter.mp hf₂).2.1.symm
                    · by_cases hjl : j = l
                      · subst hjl; exact (Finset.mem_filter.mp hf₁).2.2.trans (Finset.mem_filter.mp hf₂).2.2.symm
                      · exact congrFun h ⟨j, hjk, hjl⟩)
                  (fun g _ => ⟨fun j => if h1 : j = k then ⟨0, hn⟩ else if h2 : j = l then ⟨0, hn⟩ else g ⟨j, h1, h2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlk]⟩,
                    by funext ⟨j, hj1, hj2⟩; simp [hj1, hj2]⟩)
              rw [hbij, Fintype.card_fun, Fintype.card_fin]
              have hc : Fintype.card {j : Fin m // j ≠ k ∧ j ≠ l} = m - 2 := by
                have hset : (Finset.univ.filter (fun j : Fin m => j ≠ k ∧ j ≠ l)) =
                    (Finset.univ.erase k).erase l := by
                  ext j; simp [and_comm]
                rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
                omega
              have hm2 : 2 ≤ m := by
                have : ({k, l} : Finset (Fin m)).card ≤ (Finset.univ : Finset (Fin m)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
                rw [Finset.card_pair (Ne.symm hlk), Finset.card_univ, Fintype.card_fin] at this
                exact this
              rw [hc, ← pow_add]; congr 1; omega
            have hcardR : ((Finset.univ.filter (fun f : Fin m → Fin n => f k = ⟨0, hn⟩ ∧ f l = ⟨0, hn⟩)).card : ℝ) * (n : ℝ) ^ 2 =
                (n : ℝ) ^ m := by exact_mod_cast hcard
            exact eq_div_of_mul_eq (pow_ne_zero 2 hn_pos) hcardR
        simp_rw [hsplit]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have h1 : (Finset.univ.filter (fun l : Fin m => l = k)).card = 1 := by
          have : Finset.univ.filter (fun l : Fin m => l = k) = {k} := by ext l; simp
          rw [this, Finset.card_singleton]
        have h2 : (Finset.univ.filter (fun l : Fin m => ¬ l = k)).card = m - 1 := by
          have heq : Finset.univ.filter (fun l : Fin m => ¬ l = k) = Finset.univ.erase k := by
            ext l; simp
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
        rw [h1, h2]
        have hm1 : 1 ≤ m := Fin.pos k
        simp only [nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
        ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- Combine: ∑ (1 + X)^2 = ∑ 1 + 2 ∑ X + ∑ X^2
    push_cast
    simp_rw [show ∀ f : Fin m → Fin n, (1 + (X f : ℝ)) ^ 2 =
      1 + 2 * (X f : ℝ) + (X f : ℝ) ^ 2 by intro f; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hX_sum, hX2_sum]
    have hconst : (∑ _f : Fin m → Fin n, (1 : ℝ)) = (n : ℝ) ^ m := by
      simp [Finset.sum_const, Fintype.card_fin]
    rw [hconst]
    have hm_cast : (m : ℝ) = (n : ℝ) - 2 := by
      dsimp [m]; rw [Nat.cast_sub hn2]; norm_num
    rw [hm_cast]
    field_simp [hn_pos]
    ring

end Prufer

/-! ### Part 2: Forest symmetry, double counting, and peeling recurrences -/

section ForestCombinatorics

private noncomputable def forestsFin (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  by classical exact Finset.univ.filter SimpleGraph.IsAcyclic

private noncomputable def A (n : ℕ) : ℕ := (forestsFin n).card
private noncomputable def C (n : ℕ) : ℕ :=
  by classical exact ∑ F ∈ forestsFin n, Fintype.card F.ConnectedComponent
private noncomputable def C2 (n : ℕ) : ℕ :=
  by classical exact ∑ F ∈ forestsFin n,
    Fintype.card F.ConnectedComponent * (Fintype.card F.ConnectedComponent - 1)
private noncomputable def M1 (n : ℕ) : ℕ :=
  by classical exact ∑ F ∈ forestsFin n, F.edgeFinset.card
private noncomputable def M2 (n : ℕ) : ℕ :=
  by classical exact ∑ F ∈ forestsFin n, F.edgeFinset.card ^ 2
private noncomputable def Dtot (n : ℕ) : ℕ :=
  by classical exact ∑ F ∈ forestsFin n, ∑ v : Fin n, F.degree v ^ 2

private lemma numForests_eq_card_filter (n : ℕ) (X : Set (Sym2 (Fin n))) :
    numForests (⊤ : SimpleGraph (Fin n)) X =
    by classical exact ((forestsFin n).filter (fun F => X ⊆ F.edgeSet)).card := by
  classical
  unfold numForests forestsFin
  rw [← Set.ncard_coe_finset]
  congr 1
  ext F
  simp [le_top]

private lemma numForests_empty_eq_A (n : ℕ) :
    numForests (⊤ : SimpleGraph (Fin n)) ∅ = A n := by
  classical
  rw [numForests_eq_card_filter]
  simp [A]

/-- In any forest on `Fin n`, `|E(F)| + #components(F) = n`. -/
private lemma forest_edges_add_comp {n : ℕ} {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) :
    (by classical exact F.edgeFinset.card) + (by classical exact Fintype.card F.ConnectedComponent) = n := by
  classical
  -- Each connected component induces a tree on its support
  have htree : ∀ c : F.ConnectedComponent, (F.induce c.supp).IsTree := by
    intro c
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv⟩ := c.exists_rep
      have : Nonempty c.supp := ⟨⟨v, hv⟩⟩
      refine SimpleGraph.Connected.mk (fun a b => ?_)
      have hreach : F.Reachable a.1 b.1 := by
        have ha : F.connectedComponentMk a.1 = c := a.2
        have hb : F.connectedComponentMk b.1 = c := b.2
        exact SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
      obtain ⟨p⟩ := hreach
      -- Lift walk p into induce c.supp
      suffices ∀ {x y : Fin n} (q : F.Walk x y) (hx : x ∈ c.supp) (hy : y ∈ c.supp),
          (F.induce c.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ by
        exact this p a.2 b.2
      intro x y q hx hy
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj rest ih =>
        have hx₂ : x₂ ∈ c.supp := by
          change F.connectedComponentMk x₂ = _
          rw [← SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable]
          exact hx
        exact (SimpleGraph.Adj.reachable (G := F.induce c.supp) (u := ⟨x₁, hx⟩) (v := ⟨x₂, hx₂⟩) hadj).trans (ih hx₂ hy)
    · let emb : (F.induce c.supp) →g F :=
        { toFun := Subtype.val
          map_rel' := fun h => h }
      intro v w hw
      exact hF (w.map emb) (hw.map Subtype.val_injective)
  have hcomp_eq : ∀ c : F.ConnectedComponent,
      Nat.card (F.induce c.supp).edgeSet + 1 = Nat.card c.supp := fun c =>
    (SimpleGraph.isTree_iff_connected_and_card.mp (htree c)).2
  -- Sum over all connected components
  have hsum_V : ∑ c : F.ConnectedComponent, Nat.card c.supp = n := by
    have h1 : ∀ c : F.ConnectedComponent,
        Nat.card c.supp = (Finset.univ.filter (fun v : Fin n => F.connectedComponentMk v = c)).card := by
      intro c
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      congr 1; ext v; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion (fun c : F.ConnectedComponent =>
          Finset.univ.filter (fun v : Fin n => F.connectedComponentMk v = c)) = Finset.univ := by
        ext v; simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hsum_E : ∑ c : F.ConnectedComponent, Nat.card (F.induce c.supp).edgeSet = F.edgeFinset.card := by
    have h1 : ∀ c : F.ConnectedComponent,
        Nat.card (F.induce c.supp).edgeSet =
        (F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = c)).card := by
      intro c
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      have hbij : (F.induce c.supp).edgeSet.ncard =
          (Sym2.map (Subtype.val : c.supp → Fin n) '' (F.induce c.supp).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      rw [hbij]
      congr 1
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(u, v) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨he', fun w hw => ?_⟩
              rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl <;> [exact x.2; exact y.2]
            · refine ⟨he'.symm, fun w hw => ?_⟩
              rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl <;> [exact y.2; exact x.2]
        · rintro ⟨huv, hcomp⟩
          have hu : u ∈ c.supp := hcomp u (Sym2.mem_mk_left u v)
          have hv : v ∈ c.supp := hcomp v (Sym2.mem_mk_right u v)
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion (fun c : F.ConnectedComponent =>
          F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = c)) = F.edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          constructor
          · rintro ⟨_, huv, _⟩; exact huv
          · intro huv
            refine ⟨F.connectedComponentMk u, huv, fun w hw => ?_⟩
            rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · rfl
            · exact SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable
      rw [hunion]
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        have h1' := (Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left u v)
        have h2' := (Finset.mem_filter.mp he2).2 u (Sym2.mem_mk_left u v)
        exact hne (h1'.symm.trans h2')
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset F.ConnectedComponent)) rfl
    (fun c _ => hcomp_eq c)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hsum_E, hsum_V] at hsum
  exact hsum

private lemma M1_add_C_eq (n : ℕ) : M1 n + C n = n * A n := by
  classical
  unfold M1 C A
  rw [← Finset.sum_add_distrib]
  have h : ∀ F ∈ forestsFin n, F.edgeFinset.card + Fintype.card F.ConnectedComponent = n :=
    fun F hF => forest_edges_add_comp (Finset.mem_filter.mp hF).2
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Permuting vertices preserves `numForests ⊤ X`. -/
private lemma numForests_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Set (Sym2 (Fin n))) :
    numForests (⊤ : SimpleGraph (Fin n)) (Sym2.map σ '' X) =
    numForests (⊤ : SimpleGraph (Fin n)) X := by
  classical
  rw [numForests_eq_card_filter, numForests_eq_card_filter]
  let act (F : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := F.comap σ.symm
  have hiso : ∀ F : SimpleGraph (Fin n), act F ≃g F := fun F =>
    { toEquiv := σ.symm
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hedge : ∀ F : SimpleGraph (Fin n), (act F).edgeSet = Sym2.map σ '' F.edgeSet := by
    intro F
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [act, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj, Set.mem_image]
      constructor
      · intro h
        refine ⟨s(σ.symm u, σ.symm v), h, ?_⟩
        change s(σ (σ.symm u), σ (σ.symm v)) = s(u, v)
        simp
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          change s(σ x, σ y) = s(u, v) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; simpa using he'
          · rw [← h1, ← h2]; simpa using he'.symm
  refine (Finset.card_bij (fun F _ => act F) ?_ ?_ ?_).symm
  · intro F hF
    rw [Finset.mem_filter, forestsFin, Finset.mem_filter] at hF ⊢
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro v c hc
      exact hF.1.2 (c.map (hiso F).toHom) (hc.map (hiso F).injective)
    · rw [hedge F]
      exact Set.image_mono hF.2
  · intro F₁ _ F₂ _ h
    ext u v
    have := congrArg (fun G : SimpleGraph (Fin n) => G.Adj (σ u) (σ v)) h
    simpa [act] using this
  · intro G hG
    rw [Finset.mem_filter, forestsFin, Finset.mem_filter] at hG
    refine ⟨G.comap σ, ?_, ?_⟩
    · rw [Finset.mem_filter, forestsFin, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · let iso' : G.comap σ ≃g G := { toEquiv := σ, map_rel_iff' := fun {_ _} => Iff.rfl }
        intro v c hc
        exact hG.1.2 (c.map iso'.toHom) (hc.map iso'.injective)
      · intro e he
        have hmem : Sym2.map σ e ∈ G.edgeSet := hG.2 ⟨e, he, rfl⟩
        induction e using Sym2.ind with
        | _ u v => exact hmem
    · ext u v; simp [act]

/-- Helper: there is a permutation of `Fin n` mapping any `r` distinct elements (for `r ≤ 4`)
to any other `r` distinct elements. -/
private lemma exists_perm_two {n : ℕ} {a b a' b' : Fin n} (h1 : a ≠ b) (h2 : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin n), σ a = a' ∧ σ b = b' := by
  let σ₁ := Equiv.swap a a'
  have h1' : σ₁ b ≠ a' := by
    intro h
    have : b = a := σ₁.injective (by simp [σ₁, h])
    exact h1 this.symm
  let σ₂ := Equiv.swap (σ₁ b) b'
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne h1'.symm h2
  · simp [σ₂]

private lemma exists_perm_three {n : ℕ} {a b c a' b' c' : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ σ : Equiv.Perm (Fin n), σ a = a' ∧ σ b = b' ∧ σ c = c' := by
  obtain ⟨σ₁, ha1, hb1⟩ := exists_perm_two hab hab'
  have hc1a : σ₁ c ≠ a' := fun h => hac (σ₁.injective (ha1.trans h.symm))
  have hc1b : σ₁ c ≠ b' := fun h => hbc (σ₁.injective (hb1.trans h.symm))
  let σ₂ := Equiv.swap (σ₁ c) c'
  refine ⟨σ₂ * σ₁, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, ha1, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hc1a.symm hac'
  · simp only [Equiv.Perm.mul_apply, hb1, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hc1b.symm hbc'
  · simp [σ₂]

private lemma exists_perm_four {n : ℕ} {a b c d a' b' c' d' : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d') :
    ∃ σ : Equiv.Perm (Fin n), σ a = a' ∧ σ b = b' ∧ σ c = c' ∧ σ d = d' := by
  obtain ⟨σ₁, ha1, hb1, hc1⟩ := exists_perm_three hab hac hbc hab' hac' hbc'
  have hd1a : σ₁ d ≠ a' := fun h => had (σ₁.injective (ha1.trans h.symm))
  have hd1b : σ₁ d ≠ b' := fun h => hbd (σ₁.injective (hb1.trans h.symm))
  have hd1c : σ₁ d ≠ c' := fun h => hcd (σ₁.injective (hc1.trans h.symm))
  let σ₂ := Equiv.swap (σ₁ d) d'
  refine ⟨σ₂ * σ₁, ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, ha1, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hd1a.symm had'
  · simp only [Equiv.Perm.mul_apply, hb1, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hd1b.symm hbd'
  · simp only [Equiv.Perm.mul_apply, hc1, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hd1c.symm hcd'
  · simp [σ₂]

private lemma numForests_single_eq {n : ℕ} {a b a' b' : Fin n} (h1 : a ≠ b) (h2 : a' ≠ b') :
    numForests (⊤ : SimpleGraph (Fin n)) {s(a, b)} =
    numForests (⊤ : SimpleGraph (Fin n)) {s(a', b')} := by
  obtain ⟨σ, ha, hb⟩ := exists_perm_two h1 h2
  have himg : Sym2.map σ '' ({s(a, b)} : Set (Sym2 (Fin n))) = {s(a', b')} := by
    rw [Set.image_singleton]
    change ({s(σ a, σ b)} : Set (Sym2 (Fin n))) = {s(a', b')}
    rw [ha, hb]
  rw [← himg, numForests_perm]

private lemma numForests_adj_eq {n : ℕ} {a b c a' b' c' : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    numForests (⊤ : SimpleGraph (Fin n)) {s(a, b), s(a, c)} =
    numForests (⊤ : SimpleGraph (Fin n)) {s(a', b'), s(a', c')} := by
  obtain ⟨σ, ha, hb, hc⟩ := exists_perm_three hab hac hbc hab' hac' hbc'
  have himg : Sym2.map σ '' ({s(a, b), s(a, c)} : Set (Sym2 (Fin n))) = {s(a', b'), s(a', c')} := by
    rw [Set.image_pair]
    change ({s(σ a, σ b), s(σ a, σ c)} : Set (Sym2 (Fin n))) = {s(a', b'), s(a', c')}
    rw [ha, hb, hc]
  rw [← himg, numForests_perm]

private lemma numForests_dis_eq {n : ℕ} {a b c d a' b' c' d' : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d') :
    numForests (⊤ : SimpleGraph (Fin n)) {s(a, b), s(c, d)} =
    numForests (⊤ : SimpleGraph (Fin n)) {s(a', b'), s(c', d')} := by
  obtain ⟨σ, ha, hb, hc, hd⟩ := exists_perm_four hab hac had hbc hbd hcd hab' hac' had' hbc' hbd' hcd'
  have himg : Sym2.map σ '' ({s(a, b), s(c, d)} : Set (Sym2 (Fin n))) = {s(a', b'), s(c', d')} := by
    rw [Set.image_pair]
    change ({s(σ a, σ b), s(σ c, σ d)} : Set (Sym2 (Fin n))) = {s(a', b'), s(c', d')}
    rw [ha, hb, hc, hd]
  rw [← himg, numForests_perm]

private noncomputable def Ne_cnt (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  numForests (⊤ : SimpleGraph (Fin n)) {s(⟨0, by omega⟩, ⟨1, by omega⟩)}

private noncomputable def Nadj_cnt (n : ℕ) (hn : 3 ≤ n) : ℕ :=
  numForests (⊤ : SimpleGraph (Fin n)) {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨0, by omega⟩, ⟨2, by omega⟩)}

private noncomputable def Ndis_cnt (n : ℕ) (hn : 4 ≤ n) : ℕ :=
  numForests (⊤ : SimpleGraph (Fin n)) {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨2, by omega⟩, ⟨3, by omega⟩)}

/-- Double counting single edges: `n * (n - 1) * Ne_cnt n = 2 * M1 n`. -/
private lemma double_count_single {n : ℕ} (hn : 2 ≤ n) :
    n * (n - 1) * Ne_cnt n hn = 2 * M1 n := by
  classical
  have hsum : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      numForests (⊤ : SimpleGraph (Fin n)) {s(u, v)} = 2 * M1 n := by
    have h1 : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
        numForests (⊤ : SimpleGraph (Fin n)) {s(u, v)} =
        ∑ F ∈ forestsFin n, if F.Adj u v then 1 else 0 := by
      intro u v _
      rw [numForests_eq_card_filter, Finset.card_filter]
      refine Finset.sum_congr rfl (fun F _ => ?_)
      simp [Set.singleton_subset_iff]
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, numForests (⊤ : SimpleGraph (Fin n)) {s(u, v)}
        = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ F ∈ forestsFin n, if F.Adj u v then 1 else 0 :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v hv => h1 u v hv))
      _ = ∑ F ∈ forestsFin n, ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, if F.Adj u v then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ F ∈ forestsFin n, ∑ u : Fin n, F.degree u := by
          refine Finset.sum_congr rfl (fun F _ => Finset.sum_congr rfl (fun u _ => ?_))
          rw [← Finset.card_filter, SimpleGraph.degree, SimpleGraph.neighborFinset]
          congr 1; ext v; simp; exact fun h => h.ne.symm
      _ = ∑ F ∈ forestsFin n, 2 * F.edgeFinset.card := by
          refine Finset.sum_congr rfl (fun F _ => SimpleGraph.sum_degrees_eq_twice_card_edges F)
      _ = 2 * M1 n := by rw [← Finset.mul_sum]; rfl
  have hconst : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      numForests (⊤ : SimpleGraph (Fin n)) {s(u, v)} = n * (n - 1) * Ne_cnt n hn := by
    have heq : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
        numForests (⊤ : SimpleGraph (Fin n)) {s(u, v)} = Ne_cnt n hn := by
      intro u v hv
      exact numForests_single_eq (Finset.mem_erase.mp hv).1.symm (by simp [Fin.ext_iff])
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, numForests (⊤ : SimpleGraph (Fin n)) {s(u, v)}
        = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, Ne_cnt n hn :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v hv => heq u v hv))
      _ = ∑ _u : Fin n, (n - 1) * Ne_cnt n hn := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = n * (n - 1) * Ne_cnt n hn := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  exact hconst.symm.trans hsum

/-- Double counting adjacent edge pairs: `n * (n - 1) * (n - 2) * Nadj_cnt n + 2 * M1 n = Dtot n`. -/
private lemma double_count_adj {n : ℕ} (hn : 3 ≤ n) :
    n * (n - 1) * (n - 2) * Nadj_cnt n hn + 2 * M1 n = Dtot n := by
  classical
  have hsum : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
      numForests (⊤ : SimpleGraph (Fin n)) {s(u, v), s(u, w)} + 2 * M1 n = Dtot n := by
    have h1 : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u, ∀ w ∈ (Finset.univ.erase u).erase v,
        numForests (⊤ : SimpleGraph (Fin n)) {s(u, v), s(u, w)} =
        ∑ F ∈ forestsFin n, if F.Adj u v ∧ F.Adj u w then 1 else 0 := by
      intro u v _ w _
      rw [numForests_eq_card_filter, Finset.card_filter]
      refine Finset.sum_congr rfl (fun F _ => ?_)
      simp [Set.insert_subset_iff]
    have hlhs : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
        numForests (⊤ : SimpleGraph (Fin n)) {s(u, v), s(u, w)} =
        ∑ F ∈ forestsFin n, ∑ u : Fin n, F.degree u * (F.degree u - 1) := by
      calc _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
              ∑ F ∈ forestsFin n, if F.Adj u v ∧ F.Adj u w then 1 else 0 :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v hv =>
              Finset.sum_congr rfl (fun w hw => h1 u v hv w hw)))
        _ = ∑ F ∈ forestsFin n, ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
              ∑ w ∈ (Finset.univ.erase u).erase v, if F.Adj u v ∧ F.Adj u w then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
        _ = ∑ F ∈ forestsFin n, ∑ u : Fin n, F.degree u * (F.degree u - 1) := by
            refine Finset.sum_congr rfl (fun F _ => Finset.sum_congr rfl (fun u _ => ?_))
            have hinner : ∀ v ∈ Finset.univ.erase u,
                (∑ w ∈ (Finset.univ.erase u).erase v, if F.Adj u v ∧ F.Adj u w then 1 else 0) =
                if F.Adj u v then F.degree u - 1 else 0 := by
              intro v hv
              split_ifs with huv
              · simp only [huv, true_and, ← Finset.card_filter]
                have heq : ((Finset.univ.erase u).erase v).filter (F.Adj u) =
                    (F.neighborFinset u).erase v := by
                  ext w
                  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                    SimpleGraph.mem_neighborFinset]
                  exact ⟨fun ⟨⟨hwv, _⟩, huw⟩ => ⟨hwv, huw⟩,
                    fun ⟨hwv, huw⟩ => ⟨⟨hwv, huw.ne.symm⟩, huw⟩⟩
                rw [heq, Finset.card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact huv),
                  SimpleGraph.degree]
              · simp [huv]
            rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul]
            congr 1
            rw [SimpleGraph.degree]
            congr 1; ext v; simp; exact fun h => h.ne.symm
    rw [hlhs]
    have h2M : 2 * M1 n = ∑ F ∈ forestsFin n, ∑ u : Fin n, F.degree u := by
      unfold M1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun F _ => (SimpleGraph.sum_degrees_eq_twice_card_edges F).symm)
    rw [h2M, ← Finset.sum_add_distrib]
    unfold Dtot
    refine Finset.sum_congr rfl (fun F _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    cases h : F.degree u with
    | zero => simp
    | succ d => simp [sq]; ring
  have hconst : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
      numForests (⊤ : SimpleGraph (Fin n)) {s(u, v), s(u, w)} =
      n * (n - 1) * (n - 2) * Nadj_cnt n hn := by
    have heq : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u, ∀ w ∈ (Finset.univ.erase u).erase v,
        numForests (⊤ : SimpleGraph (Fin n)) {s(u, v), s(u, w)} = Nadj_cnt n hn := by
      intro u v hv w hw
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
      have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1.symm
      exact numForests_adj_eq huv huw hvw (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])
    calc _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ _w ∈ (Finset.univ.erase u).erase v,
            Nadj_cnt n hn :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v hv =>
            Finset.sum_congr rfl (fun w hw => heq u v hv w hw)))
      _ = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (n - 2) * Nadj_cnt n hn := by
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v hv => ?_))
          rw [Finset.sum_const, Finset.card_erase_of_mem hv,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, Nat.sub_sub]
      _ = ∑ _u : Fin n, (n - 1) * ((n - 2) * Nadj_cnt n hn) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = n * (n - 1) * (n - 2) * Nadj_cnt n hn := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [← hconst]; exact hsum

/-- Double counting disjoint edge pairs:
`n * (n - 1) * (n - 2) * (n - 3) * Ndis_cnt n + 4 * Dtot n = 4 * M2 n + 4 * M1 n`. -/
private lemma double_count_dis {n : ℕ} (hn : 4 ≤ n) :
    n * (n - 1) * (n - 2) * (n - 3) * Ndis_cnt n hn + 4 * Dtot n = 4 * M2 n + 4 * M1 n := by
  classical
  -- Count ordered 4-tuples of distinct vertices (a, b, c, d) with F.Adj a b ∧ F.Adj c d
  have htuple : ∀ F : SimpleGraph (Fin n),
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b,
        ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, if F.Adj a b ∧ F.Adj c d then 1 else 0) +
      4 * (∑ v : Fin n, F.degree v ^ 2) =
      4 * F.edgeFinset.card ^ 2 + 4 * F.edgeFinset.card := by
    intro F
    -- Split (a, b) adjacent, (c, d) adjacent into:
    -- 1. {a, b} = {c, d}: 2 * (2 * |E|) = 4 * |E|
    -- 2. |{a, b} ∩ {c, d}| = 1: 4 * ∑ v, deg(v) * (deg(v) - 1) = 4 * D(F) - 8 * |E|
    -- 3. {a, b} ∩ {c, d} = ∅: the 4-tuple sum!
    -- Total over all (a, b, c, d) with F.Adj a b ∧ F.Adj c d is (2 * |E|)^2 = 4 * |E|^2.
    have htot : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if F.Adj a b ∧ F.Adj c d then 1 else 0) = 4 * F.edgeFinset.card ^ 2 := by
      have h1 : (∑ a : Fin n, ∑ b : Fin n, if F.Adj a b then 1 else 0) = 2 * F.edgeFinset.card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges F]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.card_filter, SimpleGraph.degree]
        congr 1; ext b; simp
      have hprod : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if F.Adj a b ∧ F.Adj c d then 1 else 0) =
          (∑ a : Fin n, ∑ b : Fin n, if F.Adj a b then 1 else 0) *
          (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d then 1 else 0) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
        split_ifs <;> simp_all
      rw [hprod, h1]; ring
    -- For fixed adjacent (a, b), count (c, d) with F.Adj c d and {c, d} ∩ {a, b} ≠ ∅:
    -- It equals 2 * deg(a) + 2 * deg(b) - 2 (since (a, b) and (b, a) are double-counted!)
    have hfix : ∀ a b : Fin n, F.Adj a b →
        (∑ c ∈ (Finset.univ.erase a).erase b, ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
          if F.Adj c d then 1 else 0) + (2 * F.degree a + 2 * F.degree b) =
        2 * F.edgeFinset.card + 2 := by
      intro a b hab
      have hnot_ab : (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d then 1 else 0) =
          (∑ c ∈ (Finset.univ.erase a).erase b, ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
            if F.Adj c d then 1 else 0) +
          (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d ∧ (c = a ∨ c = b ∨ d = a ∨ d = b) then 1 else 0) := by
        -- First rewrite the 4-tuple inner sum as a sum over all (c, d) with c, d ∉ {a, b}
        have heq1 : (∑ c ∈ (Finset.univ.erase a).erase b,
            ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, if F.Adj c d then 1 else 0) =
            ∑ c : Fin n, ∑ d : Fin n,
              if F.Adj c d ∧ ¬(c = a ∨ c = b ∨ d = a ∨ d = b) then 1 else 0 := by
          symm
          have h1 : ∀ c : Fin n,
              (∑ d : Fin n, if F.Adj c d ∧ ¬(c = a ∨ c = b ∨ d = a ∨ d = b) then (1 : ℕ) else 0) =
              if c ≠ a ∧ c ≠ b then
                ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, if F.Adj c d then 1 else 0
              else 0 := by
            intro c
            split_ifs with hcab
            · have hf2 : Finset.univ.filter (fun d : Fin n => d ≠ a ∧ d ≠ b ∧ d ≠ c) =
                  ((Finset.univ.erase a).erase b).erase c := by
                ext d; simp [and_assoc, and_comm]
              rw [← hf2, Finset.sum_filter]
              refine Finset.sum_congr rfl (fun d _ => ?_)
              by_cases hcd : F.Adj c d
              · have hdc : d ≠ c := hcd.ne.symm
                by_cases hda : d = a <;> by_cases hdb : d = b <;> simp_all
              · simp [hcd]
            · apply Finset.sum_eq_zero
              intro d _
              have : c = a ∨ c = b ∨ d = a ∨ d = b := by tauto
              simp [this]
          simp_rw [h1, ← Finset.sum_filter]
          congr 1
          ext c; simp [and_comm]
        rw [heq1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        by_cases h1 : F.Adj c d <;> by_cases h2 : c = a ∨ c = b ∨ d = a ∨ d = b <;> simp [h1, h2]
      have hhit : (∑ c : Fin n, ∑ d : Fin n,
          if F.Adj c d ∧ (c = a ∨ c = b ∨ d = a ∨ d = b) then 1 else 0) + 2 =
          2 * F.degree a + 2 * F.degree b := by
        -- Indicator identity for every (c, d) with F.Adj c d:
        -- (c=a) + (c=b) + (d=a) + (d=b) = (c=a ∨ c=b ∨ d=a ∨ d=b) + ((c=a ∧ d=b) ∨ (c=b ∧ d=a))
        have hind : ∀ c d : Fin n,
            (if F.Adj c d ∧ (c = a ∨ c = b ∨ d = a ∨ d = b) then (1 : ℕ) else 0) +
            (if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then 1 else 0) =
            (if F.Adj c d ∧ c = a then 1 else 0) + (if F.Adj c d ∧ c = b then 1 else 0) +
            (if F.Adj c d ∧ d = a then 1 else 0) + (if F.Adj c d ∧ d = b then 1 else 0) := by
          intro c d
          by_cases hcd : F.Adj c d
          · have hne_cd : c ≠ d := hcd.ne
            have hne_ab : a ≠ b := hab.ne
            by_cases hca : c = a <;> by_cases hcb : c = b <;>
              by_cases hda : d = a <;> by_cases hdb : d = b <;> simp_all
          · have hnot : ¬((c = a ∧ d = b) ∨ (c = b ∧ d = a)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hcd hab
              · exact hcd hab.symm
            simp [hcd, hnot]
        have hsum_ind := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun c _ =>
          Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun d _ => hind c d))
        simp_rw [Finset.sum_add_distrib] at hsum_ind
        have hpair : (∑ c : Fin n, ∑ d : Fin n, if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then 1 else 0) = 2 := by
          have : ∀ c d : Fin n, (if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then (1 : ℕ) else 0) =
              (if c = a ∧ d = b then 1 else 0) + (if c = b ∧ d = a then 1 else 0) := by
            intro c d
            by_cases h1 : c = a ∧ d = b
            · simp [h1, hab.ne]
            · by_cases h2 : c = b ∧ d = a
              · simp [h2, hab.ne.symm]
              · simp [h1, h2]
          simp_rw [this, Finset.sum_add_distrib]
          have h1 : (∑ c : Fin n, ∑ d : Fin n, if c = a ∧ d = b then (1 : ℕ) else 0) = 1 := by
            rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero (fun d _ => by simp [hc])) (by simp)]
            simp
          have h2 : (∑ c : Fin n, ∑ d : Fin n, if c = b ∧ d = a then (1 : ℕ) else 0) = 1 := by
            rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero (fun d _ => by simp [hc])) (by simp)]
            simp
          omega
        have hd1 : (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d ∧ c = a then 1 else 0) = F.degree a := by
          have : ∀ c : Fin n, (∑ d : Fin n, if F.Adj c d ∧ c = a then 1 else 0) =
              if c = a then F.degree a else 0 := by
            intro c
            split_ifs with hca
            · subst hca; simp only [and_true, ← Finset.card_filter, SimpleGraph.degree]
              congr 1; ext d; simp
            · simp [hca]
          simp [this]
        have hd2 : (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d ∧ c = b then 1 else 0) = F.degree b := by
          have : ∀ c : Fin n, (∑ d : Fin n, if F.Adj c d ∧ c = b then 1 else 0) =
              if c = b then F.degree b else 0 := by
            intro c
            split_ifs with hcb
            · subst hcb; simp only [and_true, ← Finset.card_filter, SimpleGraph.degree]
              congr 1; ext d; simp
            · simp [hcb]
          simp [this]
        have hd3 : (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d ∧ d = a then 1 else 0) = F.degree a := by
          rw [Finset.sum_comm]
          have : ∀ d : Fin n, (∑ c : Fin n, if F.Adj c d ∧ d = a then 1 else 0) =
              if d = a then F.degree a else 0 := by
            intro d
            split_ifs with hda
            · subst hda; simp only [and_true, ← Finset.card_filter, SimpleGraph.degree]
              congr 1; ext c; simp [SimpleGraph.adj_comm]
            · simp [hda]
          simp [this]
        have hd4 : (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d ∧ d = b then 1 else 0) = F.degree b := by
          rw [Finset.sum_comm]
          have : ∀ d : Fin n, (∑ c : Fin n, if F.Adj c d ∧ d = b then 1 else 0) =
              if d = b then F.degree b else 0 := by
            intro d
            split_ifs with hdb
            · subst hdb; simp only [and_true, ← Finset.card_filter, SimpleGraph.degree]
              congr 1; ext c; simp [SimpleGraph.adj_comm]
            · simp [hdb]
          simp [this]
        omega
      have hall : (∑ c : Fin n, ∑ d : Fin n, if F.Adj c d then 1 else 0) = 2 * F.edgeFinset.card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges F]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [← Finset.card_filter, SimpleGraph.degree]; congr 1; ext d; simp
      omega
    -- Now sum hfix over all (a, b) with F.Adj a b!
    have hsum_ab : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        (∑ c ∈ (Finset.univ.erase a).erase b, ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
          if F.Adj a b ∧ F.Adj c d then 1 else 0)) +
        (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if F.Adj a b then 2 * F.degree a + 2 * F.degree b else 0) =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if F.Adj a b then 2 * F.edgeFinset.card + 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hab : F.Adj a b
      · simp only [hab, true_and, ↓reduceIte]
        exact hfix a b hab
      · simp [hab]
    have hterm1 : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        if F.Adj a b then 2 * F.degree a + 2 * F.degree b else 0) =
        4 * ∑ v : Fin n, F.degree v ^ 2 := by
      have h1 : ∀ a b : Fin n, (if F.Adj a b then 2 * F.degree a + 2 * F.degree b else 0) =
          (if F.Adj a b then 2 * F.degree a else 0) + (if F.Adj a b then 2 * F.degree b else 0) := by
        intro a b; split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib]
      have ha : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if F.Adj a b then 2 * F.degree a else 0) =
          2 * ∑ a : Fin n, F.degree a ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        have hc : ((Finset.univ.erase a).filter (F.Adj a)).card = F.degree a := by
          rw [SimpleGraph.degree]; congr 1; ext b; simp; exact fun h => h.ne.symm
        rw [hc]; ring
      have hb : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if F.Adj a b then 2 * F.degree b else 0) =
          2 * ∑ b : Fin n, F.degree b ^ 2 := by
        have hfull : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if F.Adj a b then 2 * F.degree b else 0) =
            ∑ a : Fin n, ∑ b : Fin n, if F.Adj a b then 2 * F.degree b else 0 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp
        rw [hfull, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        have hc : (Finset.univ.filter (fun a => F.Adj a b)).card = F.degree b := by
          rw [SimpleGraph.degree]; congr 1; ext a; simp [SimpleGraph.adj_comm]
        rw [hc]; ring
      omega
    have hterm2 : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        if F.Adj a b then 2 * F.edgeFinset.card + 2 else 0) =
        4 * F.edgeFinset.card ^ 2 + 4 * F.edgeFinset.card := by
      have hcnt : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if F.Adj a b then 1 else 0) =
          2 * F.edgeFinset.card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges F]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.card_filter, SimpleGraph.degree]; congr 1; ext b; simp; exact fun h => h.ne.symm
      have hmul : (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          if F.Adj a b then 2 * F.edgeFinset.card + 2 else 0) =
          (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if F.Adj a b then 1 else 0) *
          (2 * F.edgeFinset.card + 2) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        split_ifs <;> simp
      rw [hmul, hcnt]; ring
    omega
  -- Now sum htuple over all F ∈ forestsFin n and swap sums
  have hsum_F := Finset.sum_congr (s₁ := forestsFin n) rfl (fun F _ => htuple F)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_F
  have hswap : (∑ F ∈ forestsFin n, ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
      ∑ c ∈ (Finset.univ.erase a).erase b, ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
        if F.Adj a b ∧ F.Adj c d then 1 else 0) =
      n * (n - 1) * (n - 2) * (n - 3) * Ndis_cnt n hn := by
    calc _ = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b,
            ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
              ∑ F ∈ forestsFin n, if F.Adj a b ∧ F.Adj c d then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
      _ = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b,
            ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, Ndis_cnt n hn := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b hb =>
            Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (fun d hd => ?_))))
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
          have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
          have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
          have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1.symm
          have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1.symm
          have hcnt : (∑ F ∈ forestsFin n, if F.Adj a b ∧ F.Adj c d then 1 else 0) =
              numForests (⊤ : SimpleGraph (Fin n)) {s(a, b), s(c, d)} := by
            rw [numForests_eq_card_filter, Finset.card_filter]
            refine Finset.sum_congr rfl (fun F _ => ?_)
            simp [Set.insert_subset_iff]
          rw [hcnt]
          exact numForests_dis_eq hab hac had hbc hbd hcd
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      _ = n * (n - 1) * (n - 2) * (n - 3) * Ndis_cnt n hn := by
          have h1 : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a, ∀ c ∈ (Finset.univ.erase a).erase b,
              (∑ _d ∈ ((Finset.univ.erase a).erase b).erase c, Ndis_cnt n hn) =
              (n - 3) * Ndis_cnt n hn := by
            intro a b hb c hc
            rw [Finset.sum_const, Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
              Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, Nat.sub_sub, Nat.sub_sub]
          have h2 : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
              (∑ _c ∈ (Finset.univ.erase a).erase b, (n - 3) * Ndis_cnt n hn) =
              (n - 2) * ((n - 3) * Ndis_cnt n hn) := by
            intro a b hb
            rw [Finset.sum_const, Finset.card_erase_of_mem hb,
              Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, Nat.sub_sub]
          have h3 : ∀ a : Fin n,
              (∑ _b ∈ Finset.univ.erase a, (n - 2) * ((n - 3) * Ndis_cnt n hn)) =
              (n - 1) * ((n - 2) * ((n - 3) * Ndis_cnt n hn)) := by
            intro a
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          calc _ = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ _c ∈ (Finset.univ.erase a).erase b,
                  (n - 3) * Ndis_cnt n hn :=
                Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b hb =>
                  Finset.sum_congr rfl (fun c hc => h1 a b hb c hc)))
            _ = ∑ a : Fin n, ∑ _b ∈ Finset.univ.erase a, (n - 2) * ((n - 3) * Ndis_cnt n hn) :=
                Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b hb => h2 a b hb))
            _ = ∑ _a : Fin n, (n - 1) * ((n - 2) * ((n - 3) * Ndis_cnt n hn)) :=
                Finset.sum_congr rfl (fun a _ => h3 a)
            _ = n * (n - 1) * (n - 2) * (n - 3) * Ndis_cnt n hn := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [hswap] at hsum_F
  exact hsum_F

/-- Disjoint union of a graph `T` on `S` and a graph `F₂` on `Sᶜ` inside `Fin n`. -/
private noncomputable def splitForest {n : ℕ} (S : Finset (Fin n))
    (T : SimpleGraph (Fin S.card)) (F₂ : SimpleGraph (Fin (n - S.card))) : SimpleGraph (Fin n) where
  Adj u v :=
    (∃ (hu : u ∈ S) (hv : v ∈ S),
      T.Adj ((S.orderIsoOfFin rfl).symm ⟨u, hu⟩) ((S.orderIsoOfFin rfl).symm ⟨v, hv⟩)) ∨
    (∃ (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ),
      let hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      F₂.Adj ((Sᶜ.orderIsoOfFin hcard).symm ⟨u, hu⟩) ((Sᶜ.orderIsoOfFin hcard).symm ⟨v, hv⟩))
  symm := ⟨by
    rintro u v (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
    · exact Or.inl ⟨hv, hu, h.symm⟩
    · exact Or.inr ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨by
    rintro u (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact h.ne rfl
    · exact h.ne rfl⟩

private lemma sum_subtype_eq_sum_filter {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    (∑ x : {a : α // p a}, f x.1) = ∑ a ∈ Finset.univ.filter p, f a := by
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private lemma splitForest_acyclic {n : ℕ} {S : Finset (Fin n)}
    {T : SimpleGraph (Fin S.card)} {F₂ : SimpleGraph (Fin (n - S.card))}
    (hT : T.IsAcyclic) (hF₂ : F₂.IsAcyclic) :
    (splitForest S T F₂).IsAcyclic := by
  let G := splitForest S T F₂
  change G.IsAcyclic
  intro v c hc
  have hcopy_cons : ∀ {a b c a' b' c' : Fin n} (h : G.Adj a b) (p : G.Walk b c)
      (ha : a = a') (hb : b = b') (hc' : c = c') (h' : G.Adj a' b'),
      SimpleGraph.Walk.cons h' (p.copy hb hc') = (SimpleGraph.Walk.cons h p).copy ha hc' := by
    rintro a b c a' b' c' h p rfl rfl rfl h'; rfl
  have hstay_S : ∀ {x y : Fin n} (p : G.Walk x y), x ∈ S → y ∈ S ∧ ∀ z ∈ p.support, z ∈ S := by
    intro x y p hx
    induction p with
    | nil => exact ⟨hx, by simp [hx]⟩
    | @cons x₁ x₂ x₃ hadj _ ih =>
      have hx₂ : x₂ ∈ S := by
        rcases hadj with ⟨_, h2, _⟩ | ⟨h1, _, _⟩
        · exact h2
        · exact absurd hx (Finset.mem_compl.mp h1)
      obtain ⟨hy, hrest⟩ := ih hx₂
      exact ⟨hy, by intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact hx; exact hrest z hz'⟩
  have hstay_Sc : ∀ {x y : Fin n} (p : G.Walk x y), x ∈ Sᶜ → y ∈ Sᶜ ∧ ∀ z ∈ p.support, z ∈ Sᶜ := by
    intro x y p hx
    induction p with
    | nil => exact ⟨hx, by intro z hz; simp at hz; exact hz ▸ hx⟩
    | @cons x₁ x₂ x₃ hadj _ ih =>
      have hx₂ : x₂ ∈ Sᶜ := by
        rcases hadj with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        · exact absurd h1 (Finset.mem_compl.mp hx)
        · exact h2
      obtain ⟨hy, hrest⟩ := ih hx₂
      exact ⟨hy, by intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact hx; exact hrest z hz'⟩
  -- Helper: if an injective hom `emb : H →g G` has `q.map emb = c` and `c.IsCycle`, then `q.IsCycle`
  have hcycle_of_map : ∀ {V : Type} {H : SimpleGraph V} (emb : H →g G)
      (hinj : Function.Injective emb) {u : V} (q : H.Walk u u)
      (hmap : (q.map emb).IsCycle), q.IsCycle := by
    intro V H emb _ u q hmap
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · have hed := hmap.edges_nodup
      rw [SimpleGraph.Walk.edges_map] at hed
      exact List.Nodup.of_map _ hed
    · cases q with
      | nil => exact absurd rfl hmap.ne_nil
      | cons _ _ => intro h; cases h
    · have hnod := hmap.support_nodup
      rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hnod
      exact List.Nodup.of_map _ hnod
  by_cases hv : v ∈ S
  · have hall := (hstay_S c hv).2
    let eS := S.orderIsoOfFin rfl
    let embS : T →g G :=
      { toFun := fun i => (eS i).1
        map_rel' := fun {a b} hab =>
          Or.inl ⟨(eS a).2, (eS b).2, by rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]; exact hab⟩ }
    have hembS_inj : Function.Injective embS := fun a b h => eS.injective (Subtype.ext h)
    have hlift : ∀ {x y : Fin n} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ S),
        ∃ q : T.Walk (eS.symm ⟨x, hp x (SimpleGraph.Walk.start_mem_support p)⟩)
            (eS.symm ⟨y, hp y (SimpleGraph.Walk.end_mem_support p)⟩),
          q.map embS = p.copy
            (congrArg Subtype.val (OrderIso.apply_symm_apply eS ⟨x, hp x (SimpleGraph.Walk.start_mem_support p)⟩)).symm
            (congrArg Subtype.val (OrderIso.apply_symm_apply eS ⟨y, hp y (SimpleGraph.Walk.end_mem_support p)⟩)).symm := by
      intro x y p hp
      induction p with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp [SimpleGraph.Walk.copy_nil]⟩
      | @cons x₁ x₂ x₃ hadj rest ih =>
        have hx₁ : x₁ ∈ S := hp x₁ (by simp)
        have hrest : ∀ z ∈ rest.support, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem _ hz)
        obtain ⟨q, hq⟩ := ih hrest
        have hadjT : T.Adj (eS.symm ⟨x₁, hx₁⟩)
            (eS.symm ⟨x₂, hrest x₂ (SimpleGraph.Walk.start_mem_support rest)⟩) := by
          rcases hadj with ⟨_, _, h⟩ | ⟨h1, _, _⟩
          · exact h
          · exact absurd hx₁ (Finset.mem_compl.mp h1)
        refine ⟨SimpleGraph.Walk.cons hadjT q, ?_⟩
        simp only [SimpleGraph.Walk.map_cons, hq]
        exact hcopy_cons hadj rest _ _ _ _
    obtain ⟨q, hq⟩ := hlift c hall
    have hmap : (q.map embS).IsCycle := by
      rw [hq]; exact (SimpleGraph.Walk.isCycle_copy ..).mpr hc
    exact hT q (hcycle_of_map embS hembS_inj q hmap)
  · have hv' : v ∈ Sᶜ := Finset.mem_compl.mpr hv
    have hall := (hstay_Sc c hv').2
    have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    let eSc := Sᶜ.orderIsoOfFin hcard
    let embSc : F₂ →g G :=
      { toFun := fun i => (eSc i).1
        map_rel' := fun {a b} hab =>
          Or.inr ⟨(eSc a).2, (eSc b).2, by
            dsimp only; rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]; exact hab⟩ }
    have hembSc_inj : Function.Injective embSc := fun a b h => eSc.injective (Subtype.ext h)
    have hlift : ∀ {x y : Fin n} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ Sᶜ),
        ∃ q : F₂.Walk (eSc.symm ⟨x, hp x (SimpleGraph.Walk.start_mem_support p)⟩)
            (eSc.symm ⟨y, hp y (SimpleGraph.Walk.end_mem_support p)⟩),
          q.map embSc = p.copy
            (congrArg Subtype.val (OrderIso.apply_symm_apply eSc ⟨x, hp x (SimpleGraph.Walk.start_mem_support p)⟩)).symm
            (congrArg Subtype.val (OrderIso.apply_symm_apply eSc ⟨y, hp y (SimpleGraph.Walk.end_mem_support p)⟩)).symm := by
      intro x y p hp
      induction p with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp [SimpleGraph.Walk.copy_nil]⟩
      | @cons x₁ x₂ x₃ hadj rest ih =>
        have hx₁ : x₁ ∈ Sᶜ := hp x₁ (by simp)
        have hrest : ∀ z ∈ rest.support, z ∈ Sᶜ := fun z hz => hp z (List.mem_cons_of_mem _ hz)
        obtain ⟨q, hq⟩ := ih hrest
        have hadjF : F₂.Adj (eSc.symm ⟨x₁, hx₁⟩)
            (eSc.symm ⟨x₂, hrest x₂ (SimpleGraph.Walk.start_mem_support rest)⟩) := by
          rcases hadj with ⟨h1, _, _⟩ | ⟨_, _, h⟩
          · exact absurd h1 (Finset.mem_compl.mp hx₁)
          · exact h
        refine ⟨SimpleGraph.Walk.cons hadjF q, ?_⟩
        simp only [SimpleGraph.Walk.map_cons, hq]
        exact hcopy_cons hadj rest _ _ _ _
    obtain ⟨q, hq⟩ := hlift c hall
    have hmap : (q.map embSc).IsCycle := by
      rw [hq]; exact (SimpleGraph.Walk.isCycle_copy ..).mpr hc
    exact hF₂ q (hcycle_of_map embSc hembSc_inj q hmap)

private lemma splitForest_comp_of_mem {n : ℕ} {S : Finset (Fin n)}
    {T : SimpleGraph (Fin S.card)} {F₂ : SimpleGraph (Fin (n - S.card))}
    (hT : T.IsTree) {u : Fin n} (hu : u ∈ S) :
    (by classical exact Finset.univ.filter (fun v => (splitForest S T F₂).connectedComponentMk v =
      (splitForest S T F₂).connectedComponentMk u)) = S := by
  classical
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro hreach
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {x y : Fin n} (q : (splitForest S T F₂).Walk x y), y ∈ S → x ∈ S := by
      intro x y q hy
      induction q with
      | nil => exact hy
      | @cons x₁ x₂ x₃ hadj _ ih =>
        have hx₂ : x₂ ∈ S := ih hy
        rcases hadj with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        · exact h1
        · exact absurd hx₂ (Finset.mem_compl.mp h2)
    exact hstay p hu
  · intro hv
    let eS := S.orderIsoOfFin rfl
    obtain ⟨p⟩ := hT.1 (eS.symm ⟨v, hv⟩) (eS.symm ⟨u, hu⟩)
    have hlift : ∀ {a b : Fin S.card} (q : T.Walk a b),
        (splitForest S T F₂).Reachable (eS a).1 (eS b).1 := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj _ ih =>
        have hadj' : (splitForest S T F₂).Adj (eS x₁).1 (eS x₂).1 :=
          Or.inl ⟨(eS x₁).2, (eS x₂).2, by rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]; exact hadj⟩
        exact hadj'.reachable.trans ih
    have h := hlift p
    rwa [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h

private lemma splitForest_card_comp {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {T : SimpleGraph (Fin S.card)} {F₂ : SimpleGraph (Fin (n - S.card))}
    (hT : T.IsTree) :
    (by classical exact Fintype.card (splitForest S T F₂).ConnectedComponent) =
    1 + (by classical exact Fintype.card F₂.ConnectedComponent) := by
  classical
  set G := splitForest S T F₂
  have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  let eSc := Sᶜ.orderIsoOfFin hcard
  obtain ⟨u₀, hu₀⟩ := hS
  set c₀ := G.connectedComponentMk u₀
  have hS_eq : ∀ v, G.connectedComponentMk v = c₀ ↔ v ∈ S := by
    intro v
    have h := splitForest_comp_of_mem (F₂ := F₂) hT hu₀
    have hv := Finset.ext_iff.mp h v
    simpa [c₀, G] using hv
  have hSc_reach : ∀ a b : Fin (n - S.card),
      F₂.Reachable a b ↔ G.Reachable (eSc a).1 (eSc b).1 := by
    intro a b
    constructor
    · intro ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj _ ih =>
        have hadj' : G.Adj (eSc x₁).1 (eSc x₂).1 :=
          Or.inr ⟨(eSc x₁).2, (eSc x₂).2, by
            dsimp only; rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]; exact hadj⟩
        exact hadj'.reachable.trans ih
    · intro ⟨p⟩
      suffices ∀ {x y : Fin n} (q : G.Walk x y) (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ),
          F₂.Reachable (eSc.symm ⟨x, hx⟩) (eSc.symm ⟨y, hy⟩) by
        have h := this p (eSc a).2 (eSc b).2
        rwa [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at h
      intro x y q hx hy
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj _ ih =>
        have hx₂ : x₂ ∈ Sᶜ := by
          rcases hadj with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
          · exact absurd h1 (Finset.mem_compl.mp hx)
          · exact h2
        have hadjF : F₂.Adj (eSc.symm ⟨x₁, hx⟩) (eSc.symm ⟨x₂, hx₂⟩) := by
          rcases hadj with ⟨h1, _, _⟩ | ⟨_, _, h⟩
          · exact absurd h1 (Finset.mem_compl.mp hx)
          · exact h
        exact hadjF.reachable.trans (ih hx₂ hy)
  -- Build equivalence G.ConnectedComponent ≃ Unit ⊕ F₂.ConnectedComponent
  let fwd : G.ConnectedComponent → Unit ⊕ F₂.ConnectedComponent :=
    Quot.lift (fun v => if hv : v ∈ S then Sum.inl ()
      else Sum.inr (F₂.connectedComponentMk (eSc.symm ⟨v, Finset.mem_compl.mpr hv⟩))) (by
        intro u v huv
        have hmem_iff : u ∈ S ↔ v ∈ S := by
          rw [← hS_eq u, ← hS_eq v, SimpleGraph.ConnectedComponent.eq.mpr huv]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [hu, hv]
        · exact absurd (hmem_iff.mp hu) hv
        · exact absurd (hmem_iff.mpr hv) hu
        · simp only [hu, hv, ↓reduceDIte]
          congr 1
          rw [SimpleGraph.ConnectedComponent.eq, hSc_reach,
            OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
          exact huv)
  let bwd : Unit ⊕ F₂.ConnectedComponent → G.ConnectedComponent
    | Sum.inl () => c₀
    | Sum.inr c => Quot.lift (fun a => G.connectedComponentMk (eSc a).1) (by
        intro a b hab
        exact SimpleGraph.ConnectedComponent.eq.mpr ((hSc_reach a b).mp hab)) c
  have hleft : Function.LeftInverse bwd fwd := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    change bwd (if hv : v ∈ S then Sum.inl ()
      else Sum.inr (F₂.connectedComponentMk (eSc.symm ⟨v, Finset.mem_compl.mpr hv⟩))) = _
    split_ifs with hv
    · exact ((hS_eq v).mpr hv).symm
    · change G.connectedComponentMk (eSc (eSc.symm ⟨v, Finset.mem_compl.mpr hv⟩)).1 = _
      rw [OrderIso.apply_symm_apply]; rfl
  have hright : Function.RightInverse bwd fwd := by
    rintro (⟨⟩ | c)
    · change (if hv : u₀ ∈ S then Sum.inl () else _) = Sum.inl ()
      simp [hu₀]
    · obtain ⟨a, rfl⟩ := c.exists_rep
      change (if hv : (eSc a).1 ∈ S then Sum.inl ()
        else Sum.inr (F₂.connectedComponentMk (eSc.symm ⟨(eSc a).1, Finset.mem_compl.mpr hv⟩))) =
        Sum.inr (F₂.connectedComponentMk a)
      have hnot : (eSc a).1 ∉ S := Finset.mem_compl.mp (eSc a).2
      simp only [hnot, ↓reduceDIte]
      congr 2
      exact OrderIso.symm_apply_apply eSc a
  have heq := Fintype.card_congr ⟨fwd, bwd, hleft, hright⟩
  simpa [Fintype.card_sum] using heq

private lemma splitForest_deg_zero {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∈ S)
    (T : SimpleGraph (Fin S.card)) (F₂ : SimpleGraph (Fin (n - S.card))) :
    (by classical exact (splitForest S T F₂).degree ⟨0, hn⟩) =
    (by classical exact T.degree ⟨0, Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩⟩) := by
  classical
  let eS := S.orderIsoOfFin rfl
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩
  have he0 : eS ⟨0, hpos⟩ = ⟨⟨0, hn⟩, h0⟩ := by
    apply Subtype.ext
    apply Fin.ext
    have hle : eS ⟨0, hpos⟩ ≤ ⟨⟨0, hn⟩, h0⟩ := by
      have := eS.monotone (show (⟨0, hpos⟩ : Fin S.card) ≤ eS.symm ⟨⟨0, hn⟩, h0⟩ from Nat.zero_le _)
      rwa [OrderIso.apply_symm_apply] at this
    exact Nat.le_zero.mp hle
  have he0_symm : eS.symm ⟨⟨0, hn⟩, h0⟩ = ⟨0, hpos⟩ := by
    rw [← he0, OrderIso.symm_apply_apply]
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset, SimpleGraph.neighborFinset]
  refine Finset.card_bij
    (fun v hv => eS.symm ⟨v, by
      have hadj : (splitForest S T F₂).Adj ⟨0, hn⟩ v := Set.mem_toFinset.mp hv
      rcases hadj with ⟨_, hvS, _⟩ | ⟨h0c, _, _⟩
      · exact hvS
      · exact absurd h0 (Finset.mem_compl.mp h0c)⟩)
    ?_ ?_ ?_
  · intro v hv
    have hadj : (splitForest S T F₂).Adj ⟨0, hn⟩ v := Set.mem_toFinset.mp hv
    rcases hadj with ⟨_, _, hT⟩ | ⟨h0c, _, _⟩
    · exact Set.mem_toFinset.mpr (by rwa [← he0_symm])
    · exact absurd h0 (Finset.mem_compl.mp h0c)
  · intro v₁ _ v₂ _ h
    exact congrArg Subtype.val (eS.symm.injective h)
  · intro j hj
    have hadjT : T.Adj ⟨0, hpos⟩ j := Set.mem_toFinset.mp hj
    refine ⟨(eS j).1, Set.mem_toFinset.mpr (Or.inl ⟨h0, (eS j).2, ?_⟩),
      OrderIso.symm_apply_apply eS j⟩
    rw [he0_symm, OrderIso.symm_apply_apply]
    exact hadjT

/-- Fundamental peeling bijection on `(F, comp)` pairs. -/
private noncomputable def peelMarkedEquiv (n : ℕ) :
    (Σ F : {F : SimpleGraph (Fin n) // F ∈ forestsFin n}, F.1.ConnectedComponent) ≃
    (Σ S : {S : Finset (Fin n) // S.Nonempty},
      {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
      {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)}) := by
  classical
  let fwd : (Σ F : {F : SimpleGraph (Fin n) // F ∈ forestsFin n}, F.1.ConnectedComponent) →
      (Σ S : {S : Finset (Fin n) // S.Nonempty},
        {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
        {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)}) :=
    fun ⟨F, c⟩ =>
      let S : Finset (Fin n) := Finset.univ.filter (fun v => F.1.connectedComponentMk v = c)
      have hS : S.Nonempty := by
        obtain ⟨v, hv⟩ := c.exists_rep
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      let eS := S.orderIsoOfFin rfl
      have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      let eSc := Sᶜ.orderIsoOfFin hcard
      let T : SimpleGraph (Fin S.card) := F.1.comap (fun i => (eS i).1)
      let F₂ : SimpleGraph (Fin (n - S.card)) := F.1.comap (fun i => (eSc i).1)
      have hF : F.1.IsAcyclic := (Finset.mem_filter.mp F.2).2
      have hT_tree : T.IsTree := by
        refine ⟨?_, ?_⟩
        · have : Nonempty (Fin S.card) := ⟨⟨0, Finset.card_pos.mpr hS⟩⟩
          refine SimpleGraph.Connected.mk (fun a b => ?_)
          have ha : F.1.connectedComponentMk (eS a).1 = c := (Finset.mem_filter.mp (eS a).2).2
          have hb : F.1.connectedComponentMk (eS b).1 = c := (Finset.mem_filter.mp (eS b).2).2
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
          suffices ∀ {x y : Fin n} (q : F.1.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
              T.Reachable (eS.symm ⟨x, hx⟩) (eS.symm ⟨y, hy⟩) by
            have h := this p (eS a).2 (eS b).2
            rwa [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at h
          intro x y q hx hy
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj _ ih =>
            have hx₂ : x₂ ∈ S := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [← SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable]
              exact (Finset.mem_filter.mp hx).2
            have hadjT : T.Adj (eS.symm ⟨x₁, hx⟩) (eS.symm ⟨x₂, hx₂⟩) := by
              change F.1.Adj (eS (eS.symm ⟨x₁, hx⟩)).1 (eS (eS.symm ⟨x₂, hx₂⟩)).1
              simpa [eS] using hadj
            exact hadjT.reachable.trans (ih hx₂ hy)
        · let emb : T →g F.1 := ⟨fun i => (eS i).1, fun h => h⟩
          have hinj : Function.Injective emb := fun a b h => eS.injective (Subtype.ext h)
          intro v w hw
          exact hF (w.map emb) (hw.map hinj)
      have hF₂_acyc : F₂.IsAcyclic := by
        let emb : F₂ →g F.1 := ⟨fun i => (eSc i).1, fun h => h⟩
        have hinj : Function.Injective emb := fun a b h => eSc.injective (Subtype.ext h)
        intro v w hw
        exact hF (w.map emb) (hw.map hinj)
      ⟨⟨S, hS⟩, ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_tree⟩⟩,
        ⟨F₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₂_acyc⟩⟩⟩
  let bwd : (Σ S : {S : Finset (Fin n) // S.Nonempty},
        {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
        {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)}) →
      (Σ F : {F : SimpleGraph (Fin n) // F ∈ forestsFin n}, F.1.ConnectedComponent) :=
    fun ⟨S, T, F₂⟩ =>
      let G := splitForest S.1 T.1 F₂.1
      have hG : G.IsAcyclic := splitForest_acyclic
        (Finset.mem_filter.mp T.2).2.isAcyclic (Finset.mem_filter.mp F₂.2).2
      let u₀ := S.1.min' S.2
      ⟨⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩⟩, G.connectedComponentMk u₀⟩
  refine ⟨fwd, bwd, ?_, ?_⟩
  · rintro ⟨⟨F, hF⟩, c⟩
    set S := Finset.univ.filter (fun v => F.connectedComponentMk v = c)
    have hS : S.Nonempty := by
      obtain ⟨v, hv⟩ := c.exists_rep
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hF_eq : splitForest S (F.comap (fun i => ((S.orderIsoOfFin rfl) i).1))
        (F.comap (fun i => ((Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])) i).1)) = F := by
      ext u v
      simp only [splitForest, SimpleGraph.comap_adj, OrderIso.apply_symm_apply]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
      · intro huv
        by_cases hu : u ∈ S
        · have hv : v ∈ S := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [← SimpleGraph.ConnectedComponent.eq.mpr huv.reachable]
            exact (Finset.mem_filter.mp hu).2
          exact Or.inl ⟨hu, hv, huv⟩
        · have hv : v ∉ S := by
            intro hvS
            apply hu
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [SimpleGraph.ConnectedComponent.eq.mpr huv.reachable]
            exact (Finset.mem_filter.mp hvS).2
          exact Or.inr ⟨Finset.mem_compl.mpr hu, Finset.mem_compl.mpr hv, huv⟩
    have hc_eq : F.connectedComponentMk (S.min' hS) = c :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine Sigma.ext (Subtype.ext hF_eq) ?_
    dsimp only [bwd, fwd]
    generalize hG_def : splitForest S _ _ = G at hF_eq ⊢
    subst hF_eq
    exact heq_of_eq hc_eq
  · rintro ⟨⟨S, hS⟩, ⟨T, hT⟩, ⟨F₂, hF₂⟩⟩
    have hT_tree : T.IsTree := (Finset.mem_filter.mp hT).2
    have hS_rec : Finset.univ.filter (fun v => (splitForest S T F₂).connectedComponentMk v =
        (splitForest S T F₂).connectedComponentMk (S.min' hS)) = S :=
      splitForest_comp_of_mem hT_tree (Finset.min'_mem S hS)
    refine Sigma.ext (Subtype.ext hS_rec) ?_
    have hpair : ∀ (S' : Finset (Fin n)) (hEq : S' = S)
        (hT' : (splitForest S T F₂).comap (fun i : Fin S'.card => (S'.orderIsoOfFin rfl i).1) ∈ treesFin S'.card)
        (hF' : (splitForest S T F₂).comap (fun i : Fin (n - S'.card) =>
          (S'ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin]) i).1) ∈ forestsFin (n - S'.card)),
        HEq ((⟨(splitForest S T F₂).comap (fun i : Fin S'.card => (S'.orderIsoOfFin rfl i).1), hT'⟩,
              ⟨(splitForest S T F₂).comap (fun i : Fin (n - S'.card) =>
                (S'ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin]) i).1), hF'⟩) :
             {T : SimpleGraph (Fin S'.card) // T ∈ treesFin S'.card} ×
             {F₂ : SimpleGraph (Fin (n - S'.card)) // F₂ ∈ forestsFin (n - S'.card)})
            ((⟨T, hT⟩, ⟨F₂, hF₂⟩) :
             {T : SimpleGraph (Fin S.card) // T ∈ treesFin S.card} ×
             {F₂ : SimpleGraph (Fin (n - S.card)) // F₂ ∈ forestsFin (n - S.card)}) := by
      rintro S' hEq hT' hF'
      subst hEq
      apply heq_of_eq
      apply Prod.ext
      · apply Subtype.ext
        ext a b
        simp only [SimpleGraph.comap_adj, splitForest]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨h1, _, _⟩)
          · rwa [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at h
          · exact absurd ((S'.orderIsoOfFin rfl) a).2 (Finset.mem_compl.mp h1)
        · intro h
          exact Or.inl ⟨((S'.orderIsoOfFin rfl) a).2, ((S'.orderIsoOfFin rfl) b).2,
            by rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]; exact h⟩
      · apply Subtype.ext
        ext a b
        have hcard : S'ᶜ.card = n - S'.card := by rw [Finset.card_compl, Fintype.card_fin]
        simp only [SimpleGraph.comap_adj, splitForest]
        constructor
        · rintro (⟨h1, _, _⟩ | ⟨_, _, h⟩)
          · exact absurd h1 (Finset.mem_compl.mp ((S'ᶜ.orderIsoOfFin hcard) a).2)
          · rwa [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at h
        · intro h
          exact Or.inr ⟨((S'ᶜ.orderIsoOfFin hcard) a).2, ((S'ᶜ.orderIsoOfFin hcard) b).2,
            by rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]; exact h⟩
    exact hpair _ hS_rec _ _

/-- Vertex-0 peeling bijection on `forestsFin n` for `n ≥ 1`. -/
private noncomputable def peelZeroEquiv {n : ℕ} (hn : 1 ≤ n) :
    {F : SimpleGraph (Fin n) // F ∈ forestsFin n} ≃
    (Σ S : {S : Finset (Fin n) // (⟨0, hn⟩ : Fin n) ∈ S},
      {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
      {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)}) := by
  classical
  let fwd : {F : SimpleGraph (Fin n) // F ∈ forestsFin n} →
      (Σ S : {S : Finset (Fin n) // (⟨0, hn⟩ : Fin n) ∈ S},
        {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
        {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)}) :=
    fun F =>
      let res := peelMarkedEquiv n ⟨F, F.1.connectedComponentMk ⟨0, hn⟩⟩
      ⟨⟨res.1.1, by
        change (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (fun v => F.1.connectedComponentMk v =
          F.1.connectedComponentMk ⟨0, hn⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, res.2⟩
  let bwd : (Σ S : {S : Finset (Fin n) // (⟨0, hn⟩ : Fin n) ∈ S},
        {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
        {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)}) →
      {F : SimpleGraph (Fin n) // F ∈ forestsFin n} :=
    fun ⟨S, T, F₂⟩ =>
      ⟨splitForest S.1 T.1 F₂.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          splitForest_acyclic (Finset.mem_filter.mp T.2).2.isAcyclic (Finset.mem_filter.mp F₂.2).2⟩⟩
  refine ⟨fwd, bwd, ?_, ?_⟩
  · intro F
    have h := (peelMarkedEquiv n).left_inv ⟨F, F.1.connectedComponentMk ⟨0, hn⟩⟩
    exact congrArg Sigma.fst h
  · rintro ⟨⟨S, h0⟩, ⟨T, hT⟩, ⟨F₂, hF₂⟩⟩
    have hT_tree : T.IsTree := (Finset.mem_filter.mp hT).2
    have hcomp : (splitForest S T F₂).connectedComponentMk ⟨0, hn⟩ =
        (splitForest S T F₂).connectedComponentMk (S.min' ⟨⟨0, hn⟩, h0⟩) := by
      have h1 := splitForest_comp_of_mem (F₂ := F₂) hT_tree (Finset.min'_mem S ⟨⟨0, hn⟩, h0⟩)
      have h2 := Finset.ext_iff.mp h1 ⟨0, hn⟩
      simpa [h0] using h2.mpr h0
    have h := (peelMarkedEquiv n).right_inv ⟨⟨S, ⟨⟨0, hn⟩, h0⟩⟩, ⟨T, hT⟩, ⟨F₂, hF₂⟩⟩
    have h1 : (peelMarkedEquiv n ⟨bwd ⟨⟨S, h0⟩, ⟨T, hT⟩, ⟨F₂, hF₂⟩⟩,
        (splitForest S T F₂).connectedComponentMk ⟨0, hn⟩⟩) =
        ⟨⟨S, ⟨⟨0, hn⟩, h0⟩⟩, ⟨T, hT⟩, ⟨F₂, hF₂⟩⟩ := by
      rw [hcomp]; exact h
    refine Sigma.ext (Subtype.ext (congrArg (fun x => x.1.1) h1)) ?_
    exact (Sigma.ext_iff.mp h1).2

/-- Peeling recurrence for `A n`: `A n = ∑ k ∈ Icc 1 n, (n - 1).choose (k - 1) * k^(k - 2) * A (n - k)`. -/
private lemma A_rec {n : ℕ} (hn : 1 ≤ n) :
    A n = ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (k - 1) * k ^ (k - 2) * A (n - k) := by
  classical
  have hcard : A n = Fintype.card {F : SimpleGraph (Fin n) // F ∈ forestsFin n} := by
    simp [A]
  rw [hcard, Fintype.card_congr (peelZeroEquiv hn), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [sum_subtype_eq_sum_filter (p := fun S : Finset (Fin n) => (⟨0, hn⟩ : Fin n) ∈ S)
    (f := fun S => (treesFin S.card).card * (forestsFin (n - S.card)).card)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.filter_filter]
    have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => (⟨0, hn⟩ : Fin n) ∈ S ∧ S.card = k),
        (treesFin S.card).card * (forestsFin (n - S.card)).card = k ^ (k - 2) * A (n - k) := by
      intro S hS; rw [(Finset.mem_filter.mp hS).2.2, card_treesFin hk1]; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← mul_assoc]
    congr 2
    have hbij : (Finset.univ.filter (fun S : Finset (Fin n) => (⟨0, hn⟩ : Fin n) ∈ S ∧ S.card = k)).card =
        ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard (k - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase ⟨0, hn⟩) ?_ ?_ ?_
      · intro S hS
        obtain ⟨_, h0, hkS⟩ := Finset.mem_filter.mp hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
        rw [Finset.card_erase_of_mem h0, hkS]
      · intro S₁ hS₁ S₂ hS₂ h
        have h0₁ := (Finset.mem_filter.mp hS₁).2.1
        have h0₂ := (Finset.mem_filter.mp hS₂).2.1
        rw [← Finset.insert_erase h0₁, ← Finset.insert_erase h0₂, h]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have h0T : (⟨0, hn⟩ : Fin n) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert ⟨0, hn⟩ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩,
          Finset.erase_insert h0T⟩
        rw [Finset.card_insert_of_notMem h0T, hT.2]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro S hS
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_pos.mpr ⟨⟨0, hn⟩, (Finset.mem_filter.mp hS).2⟩, by simpa using Finset.card_le_univ S⟩

/-- Peeling recurrence for `C n`: `C n = ∑ k ∈ Icc 1 n, n.choose k * k^(k - 2) * A (n - k)`. -/
private lemma C_rec (n : ℕ) :
    C n = ∑ k ∈ Finset.Icc 1 n, n.choose k * k ^ (k - 2) * A (n - k) := by
  classical
  have hcard : C n = Fintype.card (Σ F : {F : SimpleGraph (Fin n) // F ∈ forestsFin n},
      F.1.ConnectedComponent) := by
    rw [Fintype.card_sigma, C, ← Finset.sum_coe_sort (forestsFin n)]
  rw [hcard, Fintype.card_congr (peelMarkedEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [sum_subtype_eq_sum_filter (p := fun S : Finset (Fin n) => S.Nonempty)
    (f := fun S => (treesFin S.card).card * (forestsFin (n - S.card)).card)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.filter_filter]
    have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card = k),
        (treesFin S.card).card * (forestsFin (n - S.card)).card = k ^ (k - 2) * A (n - k) := by
      intro S hS
      have hSk : S.card = k := (Finset.mem_filter.mp hS).2.2
      rw [hSk, card_treesFin hk1]; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← mul_assoc]
    congr 2
    have heq : Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.mp (by omega), h⟩⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S hS
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hS).2, by simpa using Finset.card_le_univ S⟩

/-- Peeling recurrence for `C2 n`: `C2 n = ∑ k ∈ Icc 1 n, n.choose k * k^(k - 2) * C (n - k)`. -/
private lemma C2_rec (n : ℕ) :
    C2 n = ∑ k ∈ Finset.Icc 1 n, n.choose k * k ^ (k - 2) * C (n - k) := by
  classical
  have hsum : C2 n = ∑ x : (Σ F : {F : SimpleGraph (Fin n) // F ∈ forestsFin n},
      F.1.ConnectedComponent), (Fintype.card x.1.1.ConnectedComponent - 1) := by
    rw [C2, ← Finset.sum_coe_sort (forestsFin n), Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    have hconst : (∑ _y : F.1.ConnectedComponent, (Fintype.card F.1.ConnectedComponent - 1)) =
        Fintype.card F.1.ConnectedComponent * (Fintype.card F.1.ConnectedComponent - 1) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← hconst]
  rw [hsum]
  have hequiv := Fintype.sum_equiv (peelMarkedEquiv n)
    (fun x => Fintype.card x.1.1.ConnectedComponent - 1)
    (fun y => Fintype.card y.2.2.1.ConnectedComponent) (by
      intro x
      set y := peelMarkedEquiv n x
      have hx : x = (peelMarkedEquiv n).symm y := ((peelMarkedEquiv n).symm_apply_apply x).symm
      rw [hx]
      have hcard := splitForest_card_comp (F₂ := y.2.2.1) y.1.2 (Finset.mem_filter.mp y.2.1.2).2
      have hf : ((peelMarkedEquiv n).symm y).1.1 = splitForest y.1.1 y.2.1.1 y.2.2.1 := rfl
      calc Fintype.card ((peelMarkedEquiv n).symm y).1.1.ConnectedComponent - 1
          = (1 + Fintype.card y.2.2.1.ConnectedComponent) - 1 := by
            rw [hf]; exact congrArg (· - 1) (by convert hcard)
        _ = Fintype.card y.2.2.1.ConnectedComponent := by omega)
  rw [hequiv, Fintype.sum_sigma]
  have hprod : ∀ S : {S : Finset (Fin n) // S.Nonempty},
      (∑ p : {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
          {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)},
        Fintype.card p.2.1.ConnectedComponent) =
      (treesFin S.1.card).card * C (n - S.1.card) := by
    intro S
    rw [Fintype.sum_prod_type]
    have hinner : ∀ _T : {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card},
        (∑ F₂ : {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)},
          Fintype.card F₂.1.ConnectedComponent) = C (n - S.1.card) := by
      intro _T
      rw [C, ← Finset.sum_coe_sort (forestsFin (n - S.1.card))]
    have h1 : (∑ T : {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card},
        ∑ F₂ : {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)},
          Fintype.card (T, F₂).2.1.ConnectedComponent) =
        ∑ _T : {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card}, C (n - S.1.card) :=
      Finset.sum_congr rfl (fun T _ => (Finset.sum_congr rfl (fun _ _ => rfl)).trans (hinner T))
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  simp_rw [hprod]
  rw [sum_subtype_eq_sum_filter (p := fun S : Finset (Fin n) => S.Nonempty)
    (f := fun S => (treesFin S.card).card * C (n - S.card))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.filter_filter]
    have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card = k),
        (treesFin S.card).card * C (n - S.card) = k ^ (k - 2) * C (n - k) := by
      intro S hS
      have hSk : S.card = k := (Finset.mem_filter.mp hS).2.2
      rw [hSk, card_treesFin hk1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← mul_assoc]
    congr 2
    have heq : Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.mp (by omega), h⟩⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S hS
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hS).2, by simpa using Finset.card_le_univ S⟩

/-- Peeling recurrence for `Dtot n` in `ℝ`:
`(Dtot n : ℝ) = n * ∑ k ∈ Icc 1 n, (n - 1).choose (k - 1) * k^(k-2) * (5 - 11/k + 6/k^2) * A(n-k)`. -/
private lemma Dtot_rec {n : ℕ} (hn : 1 ≤ n) :
    (Dtot n : ℝ) = (n : ℝ) * ∑ k ∈ Finset.Icc 1 n,
      ((n - 1).choose (k - 1) : ℝ) * (k : ℝ) ^ (k - 2) *
        (5 - 11 / (k : ℝ) + 6 / (k : ℝ) ^ 2) * (A (n - k) : ℝ) := by
  classical
  -- Step 1: By vertex symmetry, Dtot n = n * ∑ F ∈ forestsFin n, F.degree 0 ^ 2
  have hsymm : Dtot n = n * ∑ F ∈ forestsFin n, F.degree ⟨0, hn⟩ ^ 2 := by
    unfold Dtot
    rw [Finset.sum_comm]
    have hconst : ∀ v : Fin n,
        (∑ F ∈ forestsFin n, F.degree v ^ 2) = ∑ F ∈ forestsFin n, F.degree ⟨0, hn⟩ ^ 2 := by
      intro v
      let σ := Equiv.swap v ⟨0, hn⟩
      refine Finset.sum_bij (fun F _ => F.comap σ.symm) ?_ ?_ ?_ ?_
      · intro F hF
        rw [forestsFin, Finset.mem_filter] at hF ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        let iso : F.comap σ.symm ≃g F := ⟨σ.symm, fun {_ _} => Iff.rfl⟩
        intro u c hc
        exact hF.2 (c.map iso.toHom) (hc.map iso.injective)
      · intro F₁ _ F₂ _ h
        ext a b
        have := congrArg (fun G : SimpleGraph (Fin n) => G.Adj (σ a) (σ b)) h
        simpa using this
      · intro G hG
        refine ⟨G.comap σ, ?_, by ext a b; simp⟩
        rw [forestsFin, Finset.mem_filter] at hG ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        let iso : G.comap σ ≃g G := ⟨σ, fun {_ _} => Iff.rfl⟩
        intro u c hc
        exact hG.2 (c.map iso.toHom) (hc.map iso.injective)
      · intro F _
        congr 1
        let iso : F.comap σ.symm ≃g F := ⟨σ.symm, fun {_ _} => Iff.rfl⟩
        have hdeg := iso.degree_eq ⟨0, hn⟩
        have h0 : iso ⟨0, hn⟩ = v := by change σ.symm ⟨0, hn⟩ = v; simp [σ]
        rw [h0] at hdeg
        exact hdeg
    rw [Finset.sum_congr rfl (fun v _ => hconst v), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  -- Step 2: Peel component of vertex 0
  let gTree (k : ℕ) : ℕ := if h : 1 ≤ k then ∑ T ∈ treesFin k, T.degree ⟨0, h⟩ ^ 2 else 0
  have hpeel : (∑ F ∈ forestsFin n, F.degree ⟨0, hn⟩ ^ 2) =
      ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (k - 1) * gTree k * A (n - k) := by
    rw [← Finset.sum_coe_sort (forestsFin n)]
    have hequiv := Fintype.sum_equiv (peelZeroEquiv hn)
      (fun F => F.1.degree ⟨0, hn⟩ ^ 2)
      (fun y => y.2.1.1.degree ⟨0, Finset.card_pos.mpr ⟨⟨0, hn⟩, y.1.2⟩⟩ ^ 2) (by
        intro F
        set y := peelZeroEquiv hn F
        have hF : F = (peelZeroEquiv hn).symm y := ((peelZeroEquiv hn).symm_apply_apply F).symm
        rw [hF]
        congr 1
        have hf : ((peelZeroEquiv hn).symm y).1 = splitForest y.1.1 y.2.1.1 y.2.2.1 := rfl
        rw [hf]
        exact splitForest_deg_zero hn y.1.2 y.2.1.1 y.2.2.1)
    rw [hequiv, Fintype.sum_sigma]
    have hprod : ∀ S : {S : Finset (Fin n) // (⟨0, hn⟩ : Fin n) ∈ S},
        (∑ p : {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
            {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)},
          p.1.1.degree ⟨0, Finset.card_pos.mpr ⟨⟨0, hn⟩, S.2⟩⟩ ^ 2) =
        gTree S.1.card * A (n - S.1.card) := by
      intro S
      have hpos : 1 ≤ S.1.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, S.2⟩
      rw [Fintype.sum_prod_type]
      have hinner : ∀ T : {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card},
          (∑ _F₂ : {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)},
            T.1.degree ⟨0, hpos⟩ ^ 2) = A (n - S.1.card) * T.1.degree ⟨0, hpos⟩ ^ 2 := by
        intro T
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]; rfl
      have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card}))
        rfl (fun T _ => hinner T)
      rw [h1, ← Finset.mul_sum, Finset.sum_coe_sort (treesFin S.1.card) (fun T => T.degree ⟨0, hpos⟩ ^ 2), mul_comm]
      simp only [gTree, hpos, ↓reduceDIte]
    have hsum_eq : (∑ S : {S : Finset (Fin n) // (⟨0, hn⟩ : Fin n) ∈ S},
        ∑ p : {T : SimpleGraph (Fin S.1.card) // T ∈ treesFin S.1.card} ×
            {F₂ : SimpleGraph (Fin (n - S.1.card)) // F₂ ∈ forestsFin (n - S.1.card)},
          p.1.1.degree ⟨0, Finset.card_pos.mpr ⟨⟨0, hn⟩, S.2⟩⟩ ^ 2) =
        ∑ S : {S : Finset (Fin n) // (⟨0, hn⟩ : Fin n) ∈ S}, gTree S.1.card * A (n - S.1.card) :=
      Finset.sum_congr rfl (fun S _ => hprod S)
    rw [hsum_eq, sum_subtype_eq_sum_filter (p := fun S : Finset (Fin n) => (⟨0, hn⟩ : Fin n) ∈ S)
      (f := fun S => gTree S.card * A (n - S.card))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Finset.filter_filter]
      have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => (⟨0, hn⟩ : Fin n) ∈ S ∧ S.card = k),
          gTree S.card * A (n - S.card) = gTree k * A (n - k) := by
        intro S hS; rw [(Finset.mem_filter.mp hS).2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← mul_assoc]
      congr 2
      have hbij : (Finset.univ.filter (fun S : Finset (Fin n) => (⟨0, hn⟩ : Fin n) ∈ S ∧ S.card = k)).card =
          ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun S _ => S.erase ⟨0, hn⟩) ?_ ?_ ?_
        · intro S hS
          obtain ⟨_, h0, hkS⟩ := Finset.mem_filter.mp hS
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
          rw [Finset.card_erase_of_mem h0, hkS]
        · intro S₁ hS₁ S₂ hS₂ h
          have h0₁ := (Finset.mem_filter.mp hS₁).2.1
          have h0₂ := (Finset.mem_filter.mp hS₂).2.1
          rw [← Finset.insert_erase h0₁, ← Finset.insert_erase h0₂, h]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have h0T : (⟨0, hn⟩ : Fin n) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
          refine ⟨insert ⟨0, hn⟩ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩,
            Finset.erase_insert h0T⟩
          rw [Finset.card_insert_of_notMem h0T, hT.2]; omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    · intro S hS
      rw [Finset.mem_Icc]
      exact ⟨Finset.card_pos.mpr ⟨⟨0, hn⟩, (Finset.mem_filter.mp hS).2⟩, by simpa using Finset.card_le_univ S⟩
  rw [hsymm, hpeel]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  simp only [gTree, hk1, ↓reduceDIte]
  rw [sum_deg_sq_treesFin hk1]
  ring

/-- Exact identity relating `M2 n`, `C2 n`, `C n`, and `A n` via `e(F) + c(F) = n`. -/
private lemma M2_add_eq (n : ℕ) :
    M2 n + 2 * n * C n = n ^ 2 * A n + C2 n + C n := by
  classical
  unfold M2 C A C2
  have hF : ∀ F ∈ forestsFin n,
      F.edgeFinset.card ^ 2 + 2 * n * Fintype.card F.ConnectedComponent =
      n ^ 2 + Fintype.card F.ConnectedComponent * (Fintype.card F.ConnectedComponent - 1) +
        Fintype.card F.ConnectedComponent := by
    intro F hFmem
    have hac : F.IsAcyclic := (Finset.mem_filter.mp hFmem).2
    have hec : F.edgeFinset.card + Fintype.card F.ConnectedComponent = n := by
      have h := forest_edges_add_comp hac
      convert h
    have hc_le : Fintype.card F.ConnectedComponent ≤ n := by omega
    zify [hc_le] at hec ⊢
    by_cases hc0 : Fintype.card F.ConnectedComponent = 0
    · simp only [hc0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hec ⊢
      have he : (F.edgeFinset.card : ℤ) = (n : ℤ) := by linarith
      nlinarith
    · have hc1 : 1 ≤ Fintype.card F.ConnectedComponent := Nat.pos_of_ne_zero hc0
      rw [Nat.cast_sub hc1, Nat.cast_one]
      nlinarith
  have hsum := Finset.sum_congr (s₁ := forestsFin n) rfl hF
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum
  linarith

end ForestCombinatorics

/-! ### Part 3: Stirling bounds, asymptotics, and negative association for large `K_n` -/

section Asymptotics

open Filter Topology

private lemma pow_sub_two_cast {m : ℕ} (hm : 1 ≤ m) :
    ((m ^ (m - 2) : ℕ) : ℝ) = (m : ℝ) ^ m / (m : ℝ) ^ 2 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_pow, eq_div_iff (pow_ne_zero 2 hm_pos), ← pow_add]
    congr 1; omega

private lemma factorial_upper_stirling {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hant : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one] at hant
  unfold Stirling.stirlingSeq at hant
  have hpos : 0 < Real.sqrt (2 * (k + 1 : ℕ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at hant
  calc ((k + 1).factorial : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt (2 * (k + 1 : ℕ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := hant
    _ = Real.exp 1 * Real.sqrt (k + 1 : ℕ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
        have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp

/-- The scaled forest count `aSeq n = A n / n^(n-2)` for `n ≥ 1`, and `aSeq 0 = 1`. -/
private noncomputable def aSeq (n : ℕ) : ℝ :=
  if n = 0 then 1 else (A n : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ)

private lemma aSeq_nonneg (n : ℕ) : 0 ≤ aSeq n := by
  unfold aSeq
  split_ifs <;> positivity

private lemma A_ge_cayley {n : ℕ} (hn : 1 ≤ n) : n ^ (n - 2) ≤ A n := by
  rw [A_rec hn]
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hle := Finset.single_le_sum (f := fun k => (n - 1).choose (k - 1) * k ^ (k - 2) * A (n - k))
    (fun _ _ => Nat.zero_le _) hmem
  have hA0 : A 0 = 1 := by
    classical
    unfold A forestsFin
    have hcard : (Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic)).card = 1 := by
      have : Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic) = {⊥} := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext a b; exact Fin.elim0 a
        · rintro rfl; intro v; exact Fin.elim0 v
      rw [this, Finset.card_singleton]
    exact hcard
  simp only [Nat.choose_self, one_mul, Nat.sub_self, hA0, mul_one] at hle
  exact hle

private lemma aSeq_ge_one (n : ℕ) : 1 ≤ aSeq n := by
  unfold aSeq
  split_ifs with h
  · exact le_rfl
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero h
    have hpos : (0 : ℝ) < ((n ^ (n - 2) : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos, one_mul]
    exact_mod_cast A_ge_cayley hn

/-- The peeling kernel `K n k = (n - 1).choose (k - 1) * k^(k-2) * (n-k)^(n-k-2) / n^(n-2)`. -/
private noncomputable def peelK (n k : ℕ) : ℝ :=
  ((n - 1).choose (k - 1) : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
    (((n - k) ^ (n - k - 2) : ℕ) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ)

private lemma peelK_nonneg (n k : ℕ) : 0 ≤ peelK n k := by
  unfold peelK; positivity

private lemma aSeq_rec {n : ℕ} (hn : 1 ≤ n) :
    aSeq n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), peelK n k * aSeq (n - k) := by
  have hn0 : n ≠ 0 := by omega
  have hpos : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 := by positivity
  unfold aSeq
  simp only [hn0, ↓reduceIte]
  rw [A_rec hn]
  push_cast
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert hnotmem, Nat.choose_self, Nat.sub_self]
  have hA0 : A 0 = 1 := by
    classical
    unfold A forestsFin
    have : Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic) = {⊥} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext a; exact Fin.elim0 a
      · rintro rfl; intro v; exact Fin.elim0 v
    rw [this, Finset.card_singleton]
  have hpos' : (n : ℝ) ^ (n - 2) ≠ 0 := by positivity
  simp only [Nat.cast_one, one_mul, hA0, mul_one, add_div, div_self hpos', Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hnk : n - k ≠ 0 := by have := (Finset.mem_Icc.mp hk).2; omega
  have hnk_pos : (((n - k) ^ (n - k - 2) : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [hnk, ↓reduceIte, peelK]
  field_simp
  push_cast
  ring

/-- Stirling upper bound on `peelK n k` for `1 ≤ k ≤ n - 1`. -/
private lemma peelK_le_stirling {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    peelK n k ≤ (Real.exp 1 / (2 * Real.pi)) *
      ((n : ℝ) * Real.sqrt n) /
      (((k : ℝ) * Real.sqrt k) * ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- Rewrite choose in terms of factorials: (n-1).choose (k-1) = (k / n) * (n! / (k! * (n-k)!))
  have hchoose : ((n - 1).choose (k - 1) : ℝ) =
      ((k : ℝ) / (n : ℝ)) * ((n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) := by
    have h1 : k * n.choose k = n * (n - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hsub1 : n - 1 + 1 = n := by omega
      have hsub2 : k - 1 + 1 = k := by omega
      rw [hsub1, hsub2] at h
      linarith
    have h2 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have h1' : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast h1
    have h2' : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast h2
    have hfac_pos : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp
    calc ((n - 1).choose (k - 1) : ℝ) * (n : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)
        = ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by ring
      _ = ((k : ℝ) * (n.choose k : ℝ)) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by rw [← h1']
      _ = (k : ℝ) * ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by ring
      _ = (k : ℝ) * (n.factorial : ℝ) := by rw [h2']
  -- Apply Stirling bounds
  have hU := factorial_upper_stirling hn1
  have hLk := Stirling.le_factorial_stirling k
  have hLnk := Stirling.le_factorial_stirling (n - k)
  have hLk_pos : 0 < Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hLnk_pos : 0 < Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) := by
    positivity
  have hfac_ratio : (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) ≤
      (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
      ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) *
       (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
    gcongr
  -- Simplify powers of e
  have hexp_cancel : (Real.exp 1) ^ n = (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) := by
    rw [← pow_add]; congr 1; omega
  -- Simplify sqrt(2*pi*k) * sqrt(2*pi*(n-k)) = 2*pi * sqrt(k) * sqrt(n-k)
  have hsqrt_prod : Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ)) =
      2 * Real.pi * Real.sqrt k * Real.sqrt (n - k : ℕ) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (2 * Real.pi) * Real.sqrt k * (Real.sqrt (2 * Real.pi) * Real.sqrt (n - k : ℕ))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * Real.sqrt k * Real.sqrt (n - k : ℕ) := by ring
      _ = 2 * Real.pi * Real.sqrt k * Real.sqrt (n - k : ℕ) := by rw [hsq]
  unfold peelK
  rw [hchoose, pow_sub_two_cast hk1, pow_sub_two_cast hnk1, pow_sub_two_cast hn1]
  have hstep : ((k : ℝ) / (n : ℝ)) * ((n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
      ((k : ℝ) ^ k / (k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k : ℕ) : ℝ) ^ 2) /
      ((n : ℝ) ^ n / (n : ℝ) ^ 2) ≤
      ((k : ℝ) / (n : ℝ)) *
      ((Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
       ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) *
        (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) *
      ((k : ℝ) ^ k / (k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k : ℕ) : ℝ) ^ 2) /
      ((n : ℝ) ^ n / (n : ℝ) ^ 2) := by
    gcongr
  refine hstep.trans_eq ?_
  rw [div_pow, div_pow, div_pow, hexp_cancel]
  have hrearr : (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) ^ k / (Real.exp 1) ^ k)) *
      (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) ^ (n - k) / (Real.exp 1) ^ (n - k))) =
      (2 * Real.pi * Real.sqrt k * Real.sqrt (n - k : ℕ)) *
      ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / ((Real.exp 1) ^ k * (Real.exp 1) ^ (n - k))) := by
    rw [← hsqrt_prod]; ring
  rw [hrearr]
  have h1 : Real.sqrt k ≠ 0 := by positivity
  have h2 : Real.sqrt (n - k : ℕ) ≠ 0 := by positivity
  have h3 : (n : ℝ) ^ n ≠ 0 := by positivity
  have h4 : (k : ℝ) ^ k ≠ 0 := by positivity
  have h5 : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := by positivity
  have h6 : (Real.exp 1) ^ k ≠ 0 := by positivity
  have h7 : (Real.exp 1) ^ (n - k) ≠ 0 := by positivity
  field_simp

private lemma exp_one_div_two_pi_lt_half : Real.exp 1 / (2 * Real.pi) < 1 / 2 := by
  have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Telescoping bound `∑ j ∈ Icc a b, 1 / j^2 ≤ 1 / (a - 1)` for `2 ≤ a`. -/
private lemma sum_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  by_cases hab : a ≤ b
  · have hstep : ∀ j ∈ Finset.Icc a b,
        (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
      intro j hj
      have hj2 : 2 ≤ j := le_trans ha (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hj1_pos : (0 : ℝ) < (j - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub, div_sub_div _ _ (by linarith) (ne_of_gt hj_pos)]
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    calc ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.Icc a b, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
          clear hstep
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]
            ring
      _ ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith
  · have : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [this, Finset.sum_empty]
    positivity

/-- Telescoping bound `∑ k ∈ Icc 1 m, 1 / (k * sqrt k) ≤ 3`. -/
private lemma sum_inv_mul_sqrt_le (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 3 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    have hstep : ∀ k ∈ Finset.Icc 2 m,
        (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤
          2 / Real.sqrt (k - 1 : ℕ) - 2 / Real.sqrt k := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hsq1 : 0 < Real.sqrt (k - 1 : ℕ) := Real.sqrt_pos.mpr hk1_pos
      have hsq2 : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hle : Real.sqrt (k - 1 : ℕ) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by rw [hsub]; linarith)
      have hdiff : (Real.sqrt k - Real.sqrt (k - 1 : ℕ)) * (Real.sqrt k + Real.sqrt (k - 1 : ℕ)) = 1 := by
        have h1 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ k)
        have h2 : Real.sqrt (k - 1 : ℕ) * Real.sqrt (k - 1 : ℕ) = (k : ℝ) - 1 := by
          rw [Real.mul_self_sqrt (by positivity), hsub]
        nlinarith
      rw [div_sub_div _ _ (ne_of_gt hsq1) (ne_of_gt hsq2)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt (by positivity)
      have hstep1 : 1 ≤ 2 * Real.sqrt k * (Real.sqrt k - Real.sqrt (k - 1 : ℕ)) := by nlinarith
      have hstep2 : Real.sqrt (k - 1 : ℕ) * Real.sqrt k ≤ (k : ℝ) := by nlinarith
      nlinarith
    have htail : ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 2 := by
      by_cases hm2 : 2 ≤ m
      · calc ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) * Real.sqrt k)
            ≤ ∑ k ∈ Finset.Icc 2 m, (2 / Real.sqrt (k - 1 : ℕ) - 2 / Real.sqrt k) :=
              Finset.sum_le_sum hstep
          _ = 2 / Real.sqrt 1 - 2 / Real.sqrt m := by
              clear hstep hm hsplit
              induction m, hm2 using Nat.le_induction with
              | base => simp
              | succ r hr ih =>
                have hIcc : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ih]
                simp only [Nat.add_sub_cancel]
                ring
          _ ≤ 2 := by
              simp only [Real.sqrt_one, div_one]
              have : (0 : ℝ) ≤ 2 / Real.sqrt m := by positivity
              linarith
      · have : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty hm2
        rw [this, Finset.sum_empty]; norm_num
    linarith

/-- Symmetric kernel bound: for `1 ≤ k ≤ n - 1` and `k ≤ n / 2` (or `n - k ≤ n / 2`),
`(n / k) * peelK n k ≤ 3 / k^2` (resp. `≤ 3 / (n - k)^2`). -/
private lemma symKernel_le_left {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    ((n : ℝ) / (k : ℝ)) * peelK n k ≤ 3 / (k : ℝ) ^ 2 := by
  have hkn : k ≤ n - 1 := by omega
  have hnk : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * k : ℝ) ≤ n := by exact_mod_cast hk2
    linarith
  have hst := peelK_le_stirling hk1 hkn
  have hhalf := exp_one_div_two_pi_lt_half
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsq_nk : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt (n - k : ℕ) := Real.sqrt_le_sqrt hnk
  have h1 : ((n : ℝ) / (k : ℝ)) * peelK n k ≤
      (1 / 2) * ((n : ℝ) ^ 2 * Real.sqrt n) /
      (((k : ℝ) ^ 2 * Real.sqrt k) * ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ)) := by
    have hmul : ((n : ℝ) / (k : ℝ)) * peelK n k ≤
        ((n : ℝ) / (k : ℝ)) * ((Real.exp 1 / (2 * Real.pi)) *
        ((n : ℝ) * Real.sqrt n) /
        (((k : ℝ) * Real.sqrt k) * ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ))) := by
      gcongr
    refine hmul.trans ?_
    have hcoef : Real.exp 1 / (2 * Real.pi) ≤ 1 / 2 := le_of_lt hhalf
    have hrew : ((n : ℝ) / (k : ℝ)) * ((Real.exp 1 / (2 * Real.pi)) * ((n : ℝ) * Real.sqrt n) /
        (((k : ℝ) * Real.sqrt k) * ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ))) =
        (Real.exp 1 / (2 * Real.pi)) * ((n : ℝ) ^ 2 * Real.sqrt n) /
        (((k : ℝ) ^ 2 * Real.sqrt k) * ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ)) := by
      field_simp
    rw [hrew]
    gcongr
  refine h1.trans ?_
  have hsq_k : (1 : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdenom : ((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2) ≤
      ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ) := by
    gcongr
  have hdiv : ((n : ℝ) ^ 2 * Real.sqrt n) / (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2)) =
      4 * Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity)]
    have hsn : Real.sqrt n ≠ 0 := by positivity
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; norm_num
  calc (1 / 2) * ((n : ℝ) ^ 2 * Real.sqrt n) /
        (((k : ℝ) ^ 2 * Real.sqrt k) * ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ))
      ≤ (1 / 2) * ((n : ℝ) ^ 2 * Real.sqrt n) /
        (((k : ℝ) ^ 2 * 1) * (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2))) := by
          have hpos_d : 0 < ((k : ℝ) ^ 2 * 1) * (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2)) := by
            positivity
          rw [mul_assoc ((k : ℝ) ^ 2 * Real.sqrt k)]
          gcongr
    _ = (1 / 2) * (((n : ℝ) ^ 2 * Real.sqrt n) / (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2))) /
          (k : ℝ) ^ 2 := by ring
    _ = (1 / 2) * (4 * Real.sqrt 2) / (k : ℝ) ^ 2 := by rw [hdiv]
    _ ≤ 3 / (k : ℝ) ^ 2 := by
          gcongr; linarith

private lemma symKernel_le_right {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n) :
    ((n : ℝ) / ((n - j : ℕ) : ℝ)) * peelK n (n - j) ≤ 3 / (j : ℝ) ^ 2 := by
  have hjn : j ≤ n - 1 := by omega
  have hkj : n - (n - j) = j := by omega
  have hsym : ((n : ℝ) / ((n - j : ℕ) : ℝ)) * peelK n (n - j) =
      ((n : ℝ) / (j : ℝ)) * peelK n j := by
    unfold peelK
    rw [hkj]
    have hchoose : (n - 1).choose (n - j - 1) * j = (n - 1).choose (j - 1) * (n - j) := by
      have h1 : (n - j) * n.choose (n - j) = n * (n - 1).choose (n - j - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (n - j - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : n - j - 1 + 1 = n - j := by omega
        rw [ha, hb] at h; linarith
      have h2 : j * n.choose j = n * (n - 1).choose (j - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : j - 1 + 1 = j := by omega
        rw [ha, hb] at h; linarith
      have h3 : n.choose (n - j) = n.choose j := Nat.choose_symm (by omega)
      rw [h3] at h1
      have hn0 : 0 < n := by omega
      nlinarith
    have hchoose' : ((n - 1).choose (n - j - 1) : ℝ) * (j : ℝ) =
        ((n - 1).choose (j - 1) : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast hchoose
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    field_simp
    nlinarith
  rw [hsym]
  exact symKernel_le_left hj1 hj2

/-- For `n ≥ 100`, the peeling kernel sum satisfies `∑ k ∈ Icc 1 (n - 1), peelK n k ≤ 9 / 10`. -/
private lemma sum_peelK_le {n : ℕ} (hn : 100 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), peelK n k ≤ 9 / 10 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hhalf := exp_one_div_two_pi_lt_half
  -- Split Icc 1 (n - 1) into Icc 1 (n / 2) and Icc (n / 2 + 1) (n - 1)
  have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Part A: 1 ≤ k ≤ n / 2 is ≤ 9 / n ≤ 9 / 100
  have hleft : ∑ k ∈ Finset.Icc 1 (n / 2), peelK n k ≤ 9 / 100 := by
    have hterm : ∀ k ∈ Finset.Icc 1 (n / 2),
        peelK n k ≤ (3 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ n / 2 := (Finset.mem_Icc.mp hk).2
      have hkn : k ≤ n - 1 := by omega
      have hst := peelK_le_stirling hk1 hkn
      have hnk : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (2 * k : ℝ) ≤ n := by exact_mod_cast (show 2 * k ≤ n by omega)
        linarith
      have hsq_nk : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt (n - k : ℕ) := Real.sqrt_le_sqrt hnk
      have hdenom : ((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2) ≤
          ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ) := by gcongr
      have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hdiv : ((n : ℝ) * Real.sqrt n) / (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2)) =
          4 * Real.sqrt 2 / (n : ℝ) := by
        rw [Real.sqrt_div (by positivity)]
        have hsn : Real.sqrt n ≠ 0 := by positivity
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; norm_num
      calc peelK n k
          ≤ (1 / 2) * ((n : ℝ) * Real.sqrt n) /
            (((k : ℝ) * Real.sqrt k) * (((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ))) := by
              refine hst.trans ?_
              have hcoef : Real.exp 1 / (2 * Real.pi) ≤ 1 / 2 := le_of_lt hhalf
              rw [mul_assoc ((k : ℝ) * Real.sqrt k)]
              gcongr
        _ ≤ (1 / 2) * ((n : ℝ) * Real.sqrt n) /
            (((k : ℝ) * Real.sqrt k) * (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2))) := by
              have : 0 < ((k : ℝ) * Real.sqrt k) * (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2)) := by
                positivity
              gcongr
        _ = (1 / 2) * (((n : ℝ) * Real.sqrt n) / (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2))) *
            (1 / ((k : ℝ) * Real.sqrt k)) := by ring
        _ = (2 * Real.sqrt 2 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) := by rw [hdiv]; ring
        _ ≤ (3 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) := by
              gcongr; linarith
    calc ∑ k ∈ Finset.Icc 1 (n / 2), peelK n k
        ≤ ∑ k ∈ Finset.Icc 1 (n / 2), (3 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) :=
          Finset.sum_le_sum hterm
      _ = (3 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n / 2), (1 : ℝ) / ((k : ℝ) * Real.sqrt k) := by
          rw [← Finset.mul_sum]
      _ ≤ (3 / (n : ℝ)) * 3 := by gcongr; exact sum_inv_mul_sqrt_le (n / 2)
      _ = 9 / (n : ℝ) := by ring
      _ ≤ 9 / 100 := by
          have : (100 : ℝ) ≤ n := by exact_mod_cast hn
          gcongr
  -- Part B: reindex k = n - j for j ∈ Icc 1 (n - 1 - n / 2)
  have hright_eq : ∑ k ∈ Finset.Icc (n / 2 + 1) (n - 1), peelK n k =
      ∑ j ∈ Finset.Icc 1 (n - 1 - n / 2), peelK n (n - j) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      congr 1; omega
  rw [hright_eq]
  -- Split j into {1, 2, 3} and Icc 4 (n - 1 - n / 2)
  have hsplitR : Finset.Icc 1 (n - 1 - n / 2) =
      insert 1 (insert 2 (insert 3 (Finset.Icc 4 (n - 1 - n / 2)))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplitR, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  -- Bound j = 1: peelK n (n - 1) = ((n - 1) / n)^(n - 2) ≤ 41 / 100
  have hj1 : peelK n (n - 1) ≤ 41 / 100 := by
    have hval : peelK n (n - 1) = (1 - 1 / (n : ℝ)) ^ (n - 2) := by
      unfold peelK
      have hsub : n - (n - 1) = 1 := by omega
      have hch : (n - 1).choose (n - 1 - 1) = n - 1 := by
        have h1 : n - 1 = (n - 2) + 1 := by omega
        rw [h1, Nat.add_sub_cancel, Nat.choose_succ_self_right]
      rw [hsub, hch]
      simp only [show 1 - 2 = 0 from rfl, pow_zero, Nat.cast_one, mul_one]
      rw [Nat.cast_pow, Nat.cast_pow, one_sub_div (ne_of_gt hn_pos), div_pow]
      have hnum : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hnum]
      have h3 : n - 1 - 2 = n - 3 := by omega
      have hpow : ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 3) = ((n : ℝ) - 1) ^ (n - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [h3, hpow]
    rw [hval]
    have h1 : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
      have hle : 1 - 1 / (n : ℝ) ≤ Real.exp (-1 / (n : ℝ)) := by
        have h := Real.add_one_le_exp (-1 / (n : ℝ))
        linarith [show -1 / (n : ℝ) + 1 = 1 - 1 / (n : ℝ) by ring]
      calc (1 - 1 / (n : ℝ)) ^ n
          ≤ (Real.exp (-1 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (show 1 ≤ n by omega)) hle n
        _ = Real.exp ((n : ℝ) * (-1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-1) := by congr 1; field_simp
    have hsq : (99 / 100 : ℝ) ^ 2 ≤ (1 - 1 / (n : ℝ)) ^ 2 := by
      have : (100 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 / (n : ℝ) ≤ 1 / 100 := by gcongr
      gcongr; linarith
    have hexp : Real.exp (-1) ≤ 37 / 100 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_gt_d9]
    have hpow_eq : (1 - 1 / (n : ℝ)) ^ (n - 2) * (1 - 1 / (n : ℝ)) ^ 2 = (1 - 1 / (n : ℝ)) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hpos2 : (0 : ℝ) < (1 - 1 / (n : ℝ)) ^ 2 := by linarith
    nlinarith
  -- Bound j = 2: peelK n (n - 2) ≤ 1 / 10
  have hj2 : peelK n (n - 2) ≤ 1 / 10 := by
    have hval : peelK n (n - 2) ≤ (1 / 2) * (1 - 2 / (n : ℝ)) ^ (n - 3) := by
      unfold peelK
      have hsub : n - (n - 2) = 2 := by omega
      have hch : (n - 1).choose (n - 2 - 1) = (n - 1) * (n - 2) / 2 := by
        have h1 : (n - 1).choose (n - 2 - 1) = (n - 1).choose 2 := by
          rw [← Nat.choose_symm (by omega : n - 2 - 1 ≤ n - 1)]
          congr 1; omega
        rw [h1, Nat.choose_two_right]
        congr 1
      have hch' : ((n - 1).choose (n - 2 - 1) : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 2 := by
        rw [hch]
        have heven : 2 ∣ (n - 1) * (n - 2) := by
          rcases Nat.even_or_odd (n - 2) with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨(n - 1) * r, by rw [hr]; ring⟩
          · have : n - 1 = 2 * (r + 1) := by omega
            exact ⟨(r + 1) * (n - 2), by rw [this]; ring⟩
        rw [Nat.cast_div heven (by norm_num)]; push_cast; rfl
      rw [hsub, hch']
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
      rw [Nat.cast_pow, Nat.cast_pow, one_sub_div (ne_of_gt hn_pos), div_pow]
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [h1, h2]
      have h4 : n - 2 - 2 = n - 4 := by omega
      rw [h4]
      have hpow : ((n : ℝ) - 2) * ((n : ℝ) - 2) ^ (n - 4) = ((n : ℝ) - 2) ^ (n - 3) := by
        rw [← pow_succ']; congr 1; omega
      have hpow_n : (n : ℝ) ^ (n - 2) = (n : ℝ) * (n : ℝ) ^ (n - 3) := by
        rw [← pow_succ']; congr 1; omega
      have hle : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; linarith
      have hnn : (0 : ℝ) ≤ ((n : ℝ) - 2) ^ (n - 3) / (n : ℝ) ^ (n - 3) := by
        have h100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
        positivity
      calc ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * ((n : ℝ) - 2) ^ (n - 4) / (n : ℝ) ^ (n - 2)
          = (1 / 2) * (((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) - 2) ^ (n - 3) / (n : ℝ) ^ (n - 3)) := by
            rw [hpow_n, ← hpow]; field_simp
        _ ≤ (1 / 2) * 1 * (((n : ℝ) - 2) ^ (n - 3) / (n : ℝ) ^ (n - 3)) := by
            gcongr
        _ = (1 / 2) * (((n : ℝ) - 2) ^ (n - 3) / (n : ℝ) ^ (n - 3)) := by ring
    refine hval.trans ?_
    have h1 : (1 - 2 / (n : ℝ)) ^ n ≤ Real.exp (-2) := by
      have hle : 1 - 2 / (n : ℝ) ≤ Real.exp (-2 / (n : ℝ)) := by
        have h := Real.add_one_le_exp (-2 / (n : ℝ))
        linarith [show -2 / (n : ℝ) + 1 = 1 - 2 / (n : ℝ) by ring]
      calc (1 - 2 / (n : ℝ)) ^ n
          ≤ (Real.exp (-2 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (show 2 ≤ n by omega)) hle n
        _ = Real.exp ((n : ℝ) * (-2 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-2) := by congr 1; field_simp
    have hcu : (98 / 100 : ℝ) ^ 3 ≤ (1 - 2 / (n : ℝ)) ^ 3 := by
      have : (100 : ℝ) ≤ n := by exact_mod_cast hn
      have : 2 / (n : ℝ) ≤ 2 / 100 := by gcongr
      gcongr; linarith
    have hexp : Real.exp (-2) ≤ 14 / 100 := by
      have h1' : Real.exp (-1) ≤ 37 / 100 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
        linarith [Real.exp_one_gt_d9]
      have h2' : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      rw [h2']; nlinarith [Real.exp_pos (-1)]
    have hpow_eq : (1 - 2 / (n : ℝ)) ^ (n - 3) * (1 - 2 / (n : ℝ)) ^ 3 = (1 - 2 / (n : ℝ)) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hpos3 : (0 : ℝ) < (1 - 2 / (n : ℝ)) ^ 3 := by linarith
    nlinarith
  -- Bound j = 3: peelK n (n - 3) ≤ 5 / 100
  have hj3 : peelK n (n - 3) ≤ 5 / 100 := by
    have hval : peelK n (n - 3) ≤ (1 / 2) * (1 - 3 / (n : ℝ)) ^ (n - 4) := by
      unfold peelK
      have hsub : n - (n - 3) = 3 := by omega
      have hch : (n - 1).choose (n - 3 - 1) = (n - 1).choose 3 := by
        rw [← Nat.choose_symm (by omega : n - 3 - 1 ≤ n - 1)]; congr 1; omega
      have hch' : ((n - 1).choose 3 : ℝ) =
          ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) / 6 := by
        have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ n - 1 by omega)
        have hfac : (n - 1).factorial = (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by
          have ha : n - 1 = (n - 4) + 3 := by omega
          have hb : n - 2 = (n - 4) + 2 := by omega
          have hc : n - 3 = (n - 4) + 1 := by omega
          rw [ha, hb, hc]
          simp [Nat.factorial_succ]; ring
        have hsub4 : n - 1 - 3 = n - 4 := by omega
        rw [hsub4, hfac] at h
        have hpos4 : 0 < (n - 4).factorial := Nat.factorial_pos _
        have heq : (n - 1).choose 3 * 6 = (n - 1) * (n - 2) * (n - 3) := by
          have h3f : (3 : ℕ).factorial = 6 := by decide
          rw [h3f] at h
          nlinarith
        have heq' : ((n - 1).choose 3 : ℝ) * 6 =
            ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) := by exact_mod_cast heq
        linarith
      rw [hsub, hch, hch']
      simp only [show 3 - 2 = 1 from rfl, pow_one, Nat.cast_ofNat]
      rw [Nat.cast_pow, Nat.cast_pow, one_sub_div (ne_of_gt hn_pos), div_pow]
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [h1, h2, h3]
      have hpow : ((n : ℝ) - 3) * ((n : ℝ) - 3) ^ (n - 5) = ((n : ℝ) - 3) ^ (n - 4) := by
        rw [← pow_succ']; congr 1; omega
      have hpow_n : (n : ℝ) ^ (n - 2) = (n : ℝ) ^ 2 * (n : ℝ) ^ (n - 4) := by
        rw [← pow_add]; congr 1; omega
      have hle : ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have hnn3 : (0 : ℝ) ≤ ((n : ℝ) - 3) ^ (n - 4) / (n : ℝ) ^ (n - 4) := by
        have h100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith
        positivity
      calc ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 6 * ((n : ℝ) - 3) ^ (n - 5) * 3 /
            (n : ℝ) ^ (n - 2)
          = (1 / 2) * (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2) *
            (((n : ℝ) - 3) ^ (n - 4) / (n : ℝ) ^ (n - 4)) := by
              rw [hpow_n, ← hpow]; field_simp; ring
        _ ≤ (1 / 2) * 1 * (((n : ℝ) - 3) ^ (n - 4) / (n : ℝ) ^ (n - 4)) := by gcongr
        _ = (1 / 2) * (((n : ℝ) - 3) ^ (n - 4) / (n : ℝ) ^ (n - 4)) := by ring
    refine hval.trans ?_
    have h1 : (1 - 3 / (n : ℝ)) ^ n ≤ Real.exp (-3) := by
      have hle : 1 - 3 / (n : ℝ) ≤ Real.exp (-3 / (n : ℝ)) := by
        have h := Real.add_one_le_exp (-3 / (n : ℝ))
        linarith [show -3 / (n : ℝ) + 1 = 1 - 3 / (n : ℝ) by ring]
      calc (1 - 3 / (n : ℝ)) ^ n
          ≤ (Real.exp (-3 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (show 3 ≤ n by omega)) hle n
        _ = Real.exp ((n : ℝ) * (-3 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-3) := by congr 1; field_simp
    have h4 : (97 / 100 : ℝ) ^ 4 ≤ (1 - 3 / (n : ℝ)) ^ 4 := by
      have : (100 : ℝ) ≤ n := by exact_mod_cast hn
      have : 3 / (n : ℝ) ≤ 3 / 100 := by gcongr
      gcongr; linarith
    have hexp : Real.exp (-3) ≤ 6 / 100 := by
      have h1' : Real.exp (-1) ≤ 37 / 100 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
        linarith [Real.exp_one_gt_d9]
      have h3' : Real.exp (-3) = Real.exp (-1) * Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h3']
      have hp := Real.exp_pos (-1)
      have hsq : Real.exp (-1) * Real.exp (-1) ≤ (37 / 100 : ℝ) * (37 / 100) := by nlinarith
      nlinarith
    have hpow_eq : (1 - 3 / (n : ℝ)) ^ (n - 4) * (1 - 3 / (n : ℝ)) ^ 4 = (1 - 3 / (n : ℝ)) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hpos4 : (0 : ℝ) < (1 - 3 / (n : ℝ)) ^ 4 := by linarith
    nlinarith
  -- Bound j ≥ 4: peelK n (n - j) ≤ (3 / 4) / j^2, summing to ≤ (3 / 4) * (1 / 3) = 25 / 100
  have hj4 : ∑ j ∈ Finset.Icc 4 (n - 1 - n / 2), peelK n (n - j) ≤ 25 / 100 := by
    have hterm : ∀ j ∈ Finset.Icc 4 (n - 1 - n / 2), peelK n (n - j) ≤ (3 / 4) * (1 / (j : ℝ) ^ 2) := by
      intro j hj
      have hj4' : 4 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_up : j ≤ n - 1 - n / 2 := (Finset.mem_Icc.mp hj).2
      have hst := peelK_le_stirling (show 1 ≤ n - j by omega) (show n - j ≤ n - 1 by omega)
      have hsub : n - (n - j) = j := by omega
      rw [hsub] at hst
      have hnj_ge : (n : ℝ) / 2 ≤ ((n - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (2 * j : ℝ) ≤ n := by exact_mod_cast (show 2 * j ≤ n by omega)
        linarith
      have hsq_j : (2 : ℝ) ≤ Real.sqrt j := by
        have : (4 : ℝ) ≤ j := by exact_mod_cast hj4'
        calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ = Real.sqrt 4 := by norm_num
          _ ≤ Real.sqrt j := Real.sqrt_le_sqrt this
      have hsq_nj : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt (n - j : ℕ) := Real.sqrt_le_sqrt hnj_ge
      have hdenom : ((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2) ≤
          ((n - j : ℕ) : ℝ) * Real.sqrt (n - j : ℕ) := by gcongr
      have hdiv : ((n : ℝ) * Real.sqrt n) / (((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2)) =
          2 * Real.sqrt 2 := by
        rw [Real.sqrt_div (by positivity)]
        have hsn : Real.sqrt n ≠ 0 := by positivity
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp
      have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      calc peelK n (n - j)
          ≤ (1 / 2) * ((n : ℝ) * Real.sqrt n) /
            ((((n - j : ℕ) : ℝ) * Real.sqrt (n - j : ℕ)) * (j : ℝ) ^ 2 * Real.sqrt j) := by
              refine hst.trans ?_
              have hcoef : Real.exp 1 / (2 * Real.pi) ≤ 1 / 2 := le_of_lt hhalf
              gcongr
        _ ≤ (1 / 2) * ((n : ℝ) * Real.sqrt n) /
            ((((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2)) * (j : ℝ) ^ 2 * 2) := by
              have : 0 < (((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2)) * (j : ℝ) ^ 2 * 2 := by positivity
              gcongr
        _ = (1 / 4) * (((n : ℝ) * Real.sqrt n) / (((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2))) *
            (1 / (j : ℝ) ^ 2) := by ring
        _ = (Real.sqrt 2 / 2) * (1 / (j : ℝ) ^ 2) := by rw [hdiv]; ring
        _ ≤ (3 / 4) * (1 / (j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc ∑ j ∈ Finset.Icc 4 (n - 1 - n / 2), peelK n (n - j)
        ≤ ∑ j ∈ Finset.Icc 4 (n - 1 - n / 2), (3 / 4) * (1 / (j : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (3 / 4) * ∑ j ∈ Finset.Icc 4 (n - 1 - n / 2), (1 : ℝ) / (j : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (3 / 4) * (1 / ((4 - 1 : ℕ) : ℝ)) := by gcongr; exact sum_inv_sq_le (by omega)
      _ = 25 / 100 := by norm_num
  linarith

/-- Uniform boundedness of `aSeq n`: `∃ M > 0, ∀ n, aSeq n ≤ M`. -/
private lemma aSeq_bounded : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, aSeq n ≤ M := by
  let M : ℝ := max 10 ((Finset.range 100).sup' ⟨0, by simp⟩ aSeq)
  refine ⟨M, by positivity, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 100
    · exact le_trans (Finset.le_sup' aSeq (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have hn100 : 100 ≤ n := by omega
      rw [aSeq_rec (by omega)]
      have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), peelK n k * aSeq (n - k) ≤
          ∑ k ∈ Finset.Icc 1 (n - 1), peelK n k * M := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hlt : n - k < n := by have := (Finset.mem_Icc.mp hk).1; omega
        exact mul_le_mul_of_nonneg_left (ih (n - k) hlt) (peelK_nonneg n k)
      rw [← Finset.sum_mul] at hsum
      have hK := sum_peelK_le hn100
      have hM10 : (10 : ℝ) ≤ M := le_max_left _ _
      nlinarith

/-- Dominated convergence for growing finite sums `∑ k ∈ Icc 1 (m n), f n k` bounded by `C / k^2`. -/
private lemma tendsto_half_sum {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {C : ℝ} {m : ℕ → ℕ}
    (hC : 0 ≤ C) (hm : Tendsto m atTop atTop)
    (hbound : ∀ n k, 1 ≤ k → k ≤ m n → |f n k| ≤ C / (k : ℝ) ^ 2)
    (hlim : ∀ k, 1 ≤ k → Tendsto (fun n => f n k) atTop (𝓝 (g k))) :
    Summable (fun k : ℕ => g (k + 1)) ∧
    Tendsto (fun n => ∑ k ∈ Finset.Icc 1 (m n), f n k) atTop (𝓝 (∑' k : ℕ, g (k + 1))) := by
  have hg_bound : ∀ k : ℕ, 1 ≤ k → |g k| ≤ C / (k : ℝ) ^ 2 := by
    intro k hk
    have hnorm : Tendsto (fun n => |f n k|) atTop (𝓝 |g k|) := (hlim k hk).abs
    have hev : ∀ᶠ n in atTop, |f n k| ≤ C / (k : ℝ) ^ 2 := by
      filter_upwards [hm.eventually_ge_atTop k] with n hn
      exact hbound n k hk hn
    exact le_of_tendsto hnorm hev
  have hsum_dom : Summable (fun k : ℕ => C / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      h1.comp_injective Nat.succ_injective
    simpa [div_eq_mul_inv, mul_comm] using h2.mul_left C
  have hg_sum : Summable (fun k : ℕ => g (k + 1)) := by
    refine Summable.of_norm_bounded hsum_dom (fun k => ?_)
    simpa [Real.norm_eq_abs] using hg_bound (k + 1) (Nat.succ_pos k)
  refine ⟨hg_sum, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htsum : Tendsto (fun J => ∑ k ∈ Finset.range J, g (k + 1)) atTop (𝓝 (∑' k : ℕ, g (k + 1))) :=
    hg_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htsum
  obtain ⟨J₁, hJ₁⟩ := htsum (ε / 3) (by linarith)
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (3 * C / ε)
  let J : ℕ := max (max J₁ J₂) 1
  have hJ_ge1 : 1 ≤ J := le_max_right _ _
  have hJ_geJ1 : J₁ ≤ J := le_trans (le_max_left _ _) (le_max_left _ _)
  have hJ_geJ2 : J₂ ≤ J := le_trans (le_max_right _ _) (le_max_left _ _)
  have htail_g : |∑ k ∈ Finset.Icc 1 J, g k - ∑' k : ℕ, g (k + 1)| < ε / 3 := by
    have hrew : ∑ k ∈ Finset.Icc 1 J, g k = ∑ k ∈ Finset.range J, g (k + 1) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk; congr 1; omega
    rw [hrew]
    simpa [Real.dist_eq] using hJ₁ J hJ_geJ1
  have hC_div_J : C / (J : ℝ) < ε / 3 := by
    have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
    have hlt : 3 * C / ε < (J : ℝ) := lt_of_lt_of_le hJ₂ (by exact_mod_cast hJ_geJ2)
    rw [div_lt_iff₀ hε] at hlt
    rw [div_lt_iff₀ hJ_pos]
    linarith
  have hhead : Tendsto (fun n => ∑ k ∈ Finset.Icc 1 J, f n k) atTop (𝓝 (∑ k ∈ Finset.Icc 1 J, g k)) :=
    tendsto_finsetSum _ (fun k hk => hlim k (Finset.mem_Icc.mp hk).1)
  rw [Metric.tendsto_atTop] at hhead
  obtain ⟨N₁, hN₁⟩ := hhead (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hm.eventually_ge_atTop J)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hJm : J ≤ m n := hN₂ n hn2
  have hsplit : Finset.Icc 1 (m n) = Finset.Icc 1 J ∪ Finset.Icc (J + 1) (m n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 J) (Finset.Icc (J + 1) (m n)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [Real.dist_eq, hsplit, Finset.sum_union hdisj]
  have h1 : |∑ k ∈ Finset.Icc 1 J, f n k - ∑ k ∈ Finset.Icc 1 J, g k| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n hn1
  have h2 : |∑ k ∈ Finset.Icc (J + 1) (m n), f n k| ≤ C / (J : ℝ) := by
    calc |∑ k ∈ Finset.Icc (J + 1) (m n), f n k|
        ≤ ∑ k ∈ Finset.Icc (J + 1) (m n), |f n k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc (J + 1) (m n), C / (k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk' := Finset.mem_Icc.mp hk
          exact hbound n k (by omega) hk'.2
      _ = C * ∑ k ∈ Finset.Icc (J + 1) (m n), (1 : ℝ) / (k : ℝ) ^ 2 := by
          simp_rw [div_eq_mul_inv, one_mul, ← Finset.mul_sum]
      _ ≤ C * (1 / (((J + 1) - 1 : ℕ) : ℝ)) := by
          gcongr; exact sum_inv_sq_le (by omega)
      _ = C / (J : ℝ) := by simp [div_eq_mul_inv]
  have htri : |(∑ k ∈ Finset.Icc 1 J, f n k + ∑ k ∈ Finset.Icc (J + 1) (m n), f n k) -
      ∑' k : ℕ, g (k + 1)| ≤
      |∑ k ∈ Finset.Icc 1 J, f n k - ∑ k ∈ Finset.Icc 1 J, g k| +
      |∑ k ∈ Finset.Icc (J + 1) (m n), f n k| +
      |∑ k ∈ Finset.Icc 1 J, g k - ∑' k : ℕ, g (k + 1)| := by
    have := abs_add_le ((∑ k ∈ Finset.Icc 1 J, f n k - ∑ k ∈ Finset.Icc 1 J, g k) +
      ∑ k ∈ Finset.Icc (J + 1) (m n), f n k) (∑ k ∈ Finset.Icc 1 J, g k - ∑' k : ℕ, g (k + 1))
    have := abs_add_le (∑ k ∈ Finset.Icc 1 J, f n k - ∑ k ∈ Finset.Icc 1 J, g k)
      (∑ k ∈ Finset.Icc (J + 1) (m n), f n k)
    have heq : (∑ k ∈ Finset.Icc 1 J, f n k + ∑ k ∈ Finset.Icc (J + 1) (m n), f n k) -
        ∑' k : ℕ, g (k + 1) =
        ((∑ k ∈ Finset.Icc 1 J, f n k - ∑ k ∈ Finset.Icc 1 J, g k) +
         ∑ k ∈ Finset.Icc (J + 1) (m n), f n k) +
        (∑ k ∈ Finset.Icc 1 J, g k - ∑' k : ℕ, g (k + 1)) := by ring
    rw [heq]; linarith
  linarith

/-- Key pointwise limit: for fixed `k ≥ 1`, `n.choose k * (n - k)^(n - k - 2) / n^(n - 2) → e^(-k) / k!`. -/
private lemma tendsto_choose_pow_ratio (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (n.choose k : ℝ) * (((n - k) ^ (n - k - 2) : ℕ) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ))
      atTop (𝓝 (Real.exp (-(k : ℝ)) / (k.factorial : ℝ))) := by
  have h1 : Tendsto (fun n : ℕ => (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) / (k.factorial : ℝ))
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
    have hprod : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)))
        atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
      refine tendsto_finsetProd _ (fun i _ => ?_)
      have hdiv : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hdiv
    simp only [Finset.prod_const_one] at hprod
    exact hprod.div_const _
  have h2 : Tendsto (fun n : ℕ => (1 + (-(k : ℝ)) / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-(k : ℝ)))) :=
    Real.tendsto_one_add_div_pow_exp (-(k : ℝ))
  have h3 : Tendsto (fun n : ℕ => (1 - (k : ℝ) / (n : ℝ)) ^ (k + 2)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun n : ℕ => 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    simpa using hsub.pow (k + 2)
  have hcomb : Tendsto (fun n : ℕ =>
      ((∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) / (k.factorial : ℝ)) *
      ((1 + (-(k : ℝ)) / (n : ℝ)) ^ n / (1 - (k : ℝ) / (n : ℝ)) ^ (k + 2)))
      atTop (𝓝 (Real.exp (-(k : ℝ)) / (k.factorial : ℝ))) := by
    have h := h1.mul (h2.div h3 one_ne_zero)
    convert h using 2
    ring
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (k + 3)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hchoose_eq : (n.choose k : ℝ) / (n : ℝ) ^ k =
      (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) / (k.factorial : ℝ) := by
    have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
      have h : n.choose k * k.factorial = n.descFactorial k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast h
    have hdesc_prod : (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
    have hprod_div : (∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ))) / (n : ℝ) ^ k =
        ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) := by
      rw [show (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) by simp, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      field_simp
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [← hprod_div, ← hdesc_prod, ← hdesc]
    field_simp
  have hsub_ne : (1 - (k : ℝ) / (n : ℝ)) ≠ 0 := by
    intro h
    have h1 : (k : ℝ) / (n : ℝ) = 1 := by linarith
    rw [div_eq_iff hn_ne, one_mul] at h1
    have hlt : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
    linarith
  have hpow_ratio : (((n - k) ^ (n - k - 2) : ℕ) : ℝ) / (n : ℝ) ^ (n - k - 2) =
      (1 + (-(k : ℝ)) / (n : ℝ)) ^ n / (1 - (k : ℝ) / (n : ℝ)) ^ (k + 2) := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega), ← div_pow]
    have hbase : ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by field_simp
    have hbase2 : 1 + (-(k : ℝ)) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by ring
    rw [hbase, hbase2, eq_div_iff (pow_ne_zero _ hsub_ne), ← pow_add]
    congr 1; omega
  have hpow_n : ((n ^ (n - 2) : ℕ) : ℝ) = (n : ℝ) ^ k * (n : ℝ) ^ (n - k - 2) := by
    rw [Nat.cast_pow, ← pow_add]; congr 1; omega
  rw [hpow_n, ← hchoose_eq, ← hpow_ratio]
  field_simp

/-- The asymptotic constants `aInf`, `L2`, and `L3`. -/
private noncomputable def aInf : ℝ :=
  ∑' j : ℕ, (A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ)

private noncomputable def L2 : ℝ :=
  ∑' k : ℕ, (((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) *
    Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)

private noncomputable def L3 : ℝ :=
  ∑' k : ℕ, (((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) *
    Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)

/-- `aSeq n → aInf` as `n → ∞`, and `aInf ≥ 1`. -/
private lemma tendsto_aSeq : Tendsto aSeq atTop (𝓝 aInf) := by
  obtain ⟨M, hMpos, hM⟩ := aSeq_bounded
  have hhalf_tendsto : Tendsto (fun n : ℕ => n - 1 - n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; refine ⟨2 * b + 4, fun n hn => by omega⟩
  have hright := tendsto_half_sum (f := fun n j => peelK n (n - j) * aSeq j)
    (g := fun j => (A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ))
    (C := 3 * M) (m := fun n => n - 1 - n / 2) (by positivity) hhalf_tendsto
    (by
      intro n j hj1 hjm
      have h2j : 2 * j ≤ n := by omega
      have hle_sym := symKernel_le_right hj1 h2j
      have hnj_le : ((n - j : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le n j
      have hpeel_le : peelK n (n - j) ≤ 3 / (j : ℝ) ^ 2 := by
        have hnj_pos : (0 : ℝ) < (n - j : ℕ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : peelK n (n - j) ≤ ((n : ℝ) / ((n - j : ℕ) : ℝ)) * peelK n (n - j) := by
          have : (1 : ℝ) ≤ (n : ℝ) / ((n - j : ℕ) : ℝ) := by
            rw [one_le_div hnj_pos]; exact_mod_cast Nat.sub_le n j
          nlinarith [peelK_nonneg n (n - j)]
        exact h1.trans hle_sym
      rw [abs_of_nonneg (mul_nonneg (peelK_nonneg _ _) (aSeq_nonneg _))]
      calc peelK n (n - j) * aSeq j
          ≤ (3 / (j : ℝ) ^ 2) * M := mul_le_mul hpeel_le (hM j) (aSeq_nonneg j) (by positivity)
        _ = 3 * M / (j : ℝ) ^ 2 := by ring)
    (by
      intro j hj1
      have hlim_ratio := tendsto_choose_pow_ratio j hj1
      have hlim_frac : Tendsto (fun n : ℕ => ((n - j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n : ℕ => (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hsub : Tendsto (fun n : ℕ => 1 - (j : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hdiv
        refine hsub.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (j + 1)] with n hn
        rw [Nat.cast_sub (by omega)]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      have hcomb : Tendsto (fun n : ℕ =>
          (((n - j : ℕ) : ℝ) / (n : ℝ)) *
          ((n.choose j : ℝ) * (((n - j) ^ (n - j - 2) : ℕ) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ)) *
          (A j : ℝ))
          atTop (𝓝 (1 * (Real.exp (-(j : ℝ)) / (j.factorial : ℝ)) * (A j : ℝ))) :=
        (hlim_frac.mul hlim_ratio).mul tendsto_const_nhds
      have htarget : 1 * (Real.exp (-(j : ℝ)) / (j.factorial : ℝ)) * (A j : ℝ) =
          (A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ) := by ring
      rw [htarget] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 2)] with n hn
      unfold peelK aSeq
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      have hsub : n - (n - j) = j := by omega
      rw [hsub]
      have hchoose : (n - 1).choose (n - j - 1) * n = (n - j) * n.choose j := by
        have h1 : (n - j) * n.choose (n - j) = n * (n - 1).choose (n - j - 1) := by
          have h := Nat.add_one_mul_choose_eq (n - 1) (n - j - 1)
          have ha : n - 1 + 1 = n := by omega
          have hb : n - j - 1 + 1 = n - j := by omega
          rw [ha, hb] at h; linarith
        rw [Nat.choose_symm (by omega)] at h1; linarith
      have hchoose' : ((n - 1).choose (n - j - 1) : ℝ) * (n : ℝ) =
          ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by exact_mod_cast hchoose
      have hjpow_ne : ((j ^ (j - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have hnpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      nlinarith [hchoose'])
  -- Left tail: ∑ k ∈ Icc 1 (n / 2), peelK n k * aSeq (n - k) → 0 (bounded by 9 * M / n)
  have hleft_zero : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 (n / 2), peelK n k * aSeq (n - k))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => 9 * M / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall (fun n => Finset.sum_nonneg (fun k _ =>
      mul_nonneg (peelK_nonneg _ _) (aSeq_nonneg _)))) ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 100] with n hn
    have h1 : ∑ k ∈ Finset.Icc 1 (n / 2), peelK n k * aSeq (n - k) ≤
        (∑ k ∈ Finset.Icc 1 (n / 2), peelK n k) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hM _) (peelK_nonneg _ _))
    have h2 : ∑ k ∈ Finset.Icc 1 (n / 2), peelK n k ≤ 9 / (n : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc 1 (n / 2),
          peelK n k ≤ (3 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : k ≤ n / 2 := (Finset.mem_Icc.mp hk).2
        have hst := peelK_le_stirling hk1 (show k ≤ n - 1 by omega)
        have hhalf := exp_one_div_two_pi_lt_half
        have hnk : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have : (2 * k : ℝ) ≤ n := by exact_mod_cast (show 2 * k ≤ n by omega)
          linarith
        have hdenom : ((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2) ≤
            ((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ) := by
          gcongr
        have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hdiv : ((n : ℝ) * Real.sqrt n) / (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2)) =
            4 * Real.sqrt 2 / (n : ℝ) := by
          rw [Real.sqrt_div (by positivity)]
          have hsn : Real.sqrt n ≠ 0 := by positivity
          have hs2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp; norm_num
        calc peelK n k
            ≤ (1 / 2) * ((n : ℝ) * Real.sqrt n) /
              (((k : ℝ) * Real.sqrt k) * (((n - k : ℕ) : ℝ) ^ 2 * Real.sqrt (n - k : ℕ))) := by
                refine hst.trans ?_
                have hcoef : Real.exp 1 / (2 * Real.pi) ≤ 1 / 2 := le_of_lt hhalf
                rw [mul_assoc ((k : ℝ) * Real.sqrt k)]
                gcongr
          _ ≤ (1 / 2) * ((n : ℝ) * Real.sqrt n) /
              (((k : ℝ) * Real.sqrt k) * (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2))) := by
                have : 0 < ((k : ℝ) * Real.sqrt k) * (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2)) := by
                  positivity
                gcongr
          _ = (1 / 2) * (((n : ℝ) * Real.sqrt n) / (((n : ℝ) / 2) ^ 2 * Real.sqrt ((n : ℝ) / 2))) *
              (1 / ((k : ℝ) * Real.sqrt k)) := by ring
          _ = (2 * Real.sqrt 2 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) := by rw [hdiv]; ring
          _ ≤ (3 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) := by gcongr; linarith
      calc ∑ k ∈ Finset.Icc 1 (n / 2), peelK n k
          ≤ ∑ k ∈ Finset.Icc 1 (n / 2), (3 / (n : ℝ)) * (1 / ((k : ℝ) * Real.sqrt k)) :=
            Finset.sum_le_sum hterm
        _ = (3 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n / 2), (1 : ℝ) / ((k : ℝ) * Real.sqrt k) := by
            rw [← Finset.mul_sum]
        _ ≤ (3 / (n : ℝ)) * 3 := by gcongr; exact sum_inv_mul_sqrt_le (n / 2)
        _ = 9 / (n : ℝ) := by ring
    calc ∑ k ∈ Finset.Icc 1 (n / 2), peelK n k * aSeq (n - k)
        ≤ (∑ k ∈ Finset.Icc 1 (n / 2), peelK n k) * M := h1
      _ ≤ (9 / (n : ℝ)) * M := by gcongr
      _ = 9 * M / (n : ℝ) := by ring
  -- Combine: aInf = 1 + ∑' j, A(j+1) e^{-(j+1)} / (j+1)!
  have haInf_eq : aInf = 1 + ∑' j : ℕ, (A (j + 1) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ) := by
    have hsum0 : Summable (fun j : ℕ => (A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ)) :=
      (summable_nat_add_iff 1).mp hright.1
    rw [aInf, hsum0.tsum_eq_zero_add]
    have hA0 : A 0 = 1 := by
      classical
      unfold A forestsFin
      have : Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic) = {⊥} := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext a; exact Fin.elim0 a
        · rintro rfl; intro v; exact Fin.elim0 v
      rw [this, Finset.card_singleton]
    simp [hA0]
  rw [haInf_eq]
  have hsum_lim : Tendsto (fun n : ℕ =>
      1 + (∑ k ∈ Finset.Icc 1 (n / 2), peelK n k * aSeq (n - k)) +
      (∑ j ∈ Finset.Icc 1 (n - 1 - n / 2), peelK n (n - j) * aSeq j))
      atTop (𝓝 (1 + 0 + ∑' j : ℕ, (A (j + 1) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ))) :=
    (tendsto_const_nhds.add hleft_zero).add hright.2
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  rw [aSeq_rec (by omega)]
  have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, add_assoc]
  congr 2
  refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; simp only [Finset.mem_Icc] at hj
    have hsub : n - (n - j) = j := by omega
    rw [hsub]

private lemma aInf_ge_one : 1 ≤ aInf :=
  ge_of_tendsto tendsto_aSeq (Eventually.of_forall aSeq_ge_one)

private lemma summable_A_exp :
    Summable (fun j : ℕ => (A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ)) := by
  obtain ⟨M, _, hM⟩ := aSeq_bounded
  have h1 : Summable (fun j : ℕ => (A (j + 1) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ)) := by
    have hdom : Summable (fun j : ℕ => 3 * M / ((j + 1 : ℕ) : ℝ) ^ 2) := by
      have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
      simpa [div_eq_mul_inv, mul_comm] using h.mul_left (3 * M)
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hdom
    have hst := Stirling.le_factorial_stirling (j + 1)
    have hle : (A (j + 1) : ℝ) ≤ M * (((j + 1) ^ (j + 1 - 2) : ℕ) : ℝ) := by
      have h := hM (j + 1)
      unfold aSeq at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      have hpos : (0 : ℝ) < (((j + 1) ^ (j + 1 - 2) : ℕ) : ℝ) := by positivity
      rwa [div_le_iff₀ hpos] at h
    have hpow := pow_sub_two_cast (Nat.succ_pos j)
    have hfac_pos : 0 < Real.sqrt (2 * Real.pi * (j + 1 : ℕ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
      positivity
    have h1' : (A (j + 1) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ) ≤
        M * (((j + 1 : ℕ) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((j + 1 : ℕ) : ℝ)) /
        (Real.sqrt (2 * Real.pi * (j + 1 : ℕ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1)) := by
      rw [← hpow]
      gcongr
    refine h1'.trans ?_
    have hexp_eq : Real.exp (-((j + 1 : ℕ) : ℝ)) * (Real.exp 1) ^ (j + 1) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (j + 1 : ℕ)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have hj : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    have hsimp : M * (((j + 1 : ℕ) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-((j + 1 : ℕ) : ℝ)) /
        (Real.sqrt (2 * Real.pi * (j + 1 : ℕ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1)) =
        M / (Real.sqrt (2 * Real.pi * (j + 1 : ℕ)) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
      rw [div_pow]
      have h1 : (((j + 1 : ℕ) : ℝ) ^ (j + 1)) ≠ 0 := by positivity
      have h2 : (Real.exp 1) ^ (j + 1) ≠ 0 := by positivity
      have h3 : Real.sqrt (2 * Real.pi * (j + 1 : ℕ)) ≠ 0 := by positivity
      have h4 : ((j + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
      exact hexp_eq
    rw [hsimp]
    have hMnn : 0 ≤ M := by linarith [aSeq_ge_one 0, hM 0]
    calc M / (Real.sqrt (2 * Real.pi * (j + 1 : ℕ)) * ((j + 1 : ℕ) : ℝ) ^ 2)
        ≤ M / (1 * ((j + 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ = M / ((j + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ 3 * M / ((j + 1 : ℕ) : ℝ) ^ 2 := by gcongr; linarith
  exact (summable_nat_add_iff 1).mp h1

private lemma summable_L2_term :
    Summable (fun k : ℕ => (((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) *
      Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_nat_add_iff 1).mpr summable_A_exp)
  gcongr
  exact_mod_cast A_ge_cayley (Nat.succ_pos k)

private lemma summable_L3_term :
    Summable (fun k : ℕ => (((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) *
      Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_L2_term
  have hge : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
  gcongr
  exact div_le_self (by positivity) hge

/-- `C n / n^(n-2) → aInf * (1 + L2)` and hence `C n / A n → 1 + L2`. -/
private lemma tendsto_C_scaled :
    Tendsto (fun n : ℕ => (C n : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ)) atTop (𝓝 (aInf * (1 + L2))) := by
  obtain ⟨M, hMpos, hM⟩ := aSeq_bounded
  have hmL : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨2 * b, fun n hn => by omega⟩
  have hmR : Tendsto (fun n : ℕ => n - 1 - n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨2 * b + 4, fun n hn => by omega⟩
  have hsym_eq : ∀ n k : ℕ, 1 ≤ k → k ≤ n - 1 →
      (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) * (A (n - k) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ) =
      ((n : ℝ) / (k : ℝ)) * peelK n k * aSeq (n - k) := by
    intro n k hk1 hkn
    unfold peelK aSeq
    have hnk0 : n - k ≠ 0 := by omega
    simp only [hnk0, ↓reduceIte]
    have hchoose : k * n.choose k = n * (n - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have ha : n - 1 + 1 = n := by omega
      have hb : k - 1 + 1 = k := by omega
      rw [ha, hb] at h; linarith
    have hchoose' : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast hchoose
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    have hnkpow_ne : (((n - k) ^ (n - k - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    field_simp
    nlinarith [hchoose']
  -- Left half: 1 ≤ k ≤ n / 2 → aInf * L2
  have hleft := tendsto_half_sum
    (f := fun n k => (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) * (A (n - k) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ))
    (g := fun k => aInf * (((k ^ (k - 2) : ℕ) : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)))
    (C := 3 * M) (m := fun n => n / 2) (by positivity) hmL
    (by
      intro n k hk1 hkm
      have h2k : 2 * k ≤ n := by omega
      rw [hsym_eq n k hk1 (by omega),
          abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (peelK_nonneg _ _)) (aSeq_nonneg _))]
      calc ((n : ℝ) / (k : ℝ)) * peelK n k * aSeq (n - k)
          ≤ (3 / (k : ℝ) ^ 2) * M := mul_le_mul (symKernel_le_left hk1 h2k) (hM _) (aSeq_nonneg _) (by positivity)
        _ = 3 * M / (k : ℝ) ^ 2 := by ring)
    (by
      intro k hk1
      have hlim1 := tendsto_choose_pow_ratio k hk1
      have hlim2 : Tendsto (fun n : ℕ => aSeq (n - k)) atTop (𝓝 aInf) :=
        tendsto_aSeq.comp (tendsto_sub_atTop_nat k)
      have hcomb : Tendsto (fun n : ℕ =>
          ((n.choose k : ℝ) * (((n - k) ^ (n - k - 2) : ℕ) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ)) *
          ((k ^ (k - 2) : ℕ) : ℝ) * aSeq (n - k))
          atTop (𝓝 ((Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) * ((k ^ (k - 2) : ℕ) : ℝ) * aInf)) :=
        (hlim1.mul tendsto_const_nhds).mul hlim2
      have htarget : (Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) * ((k ^ (k - 2) : ℕ) : ℝ) * aInf =
          aInf * (((k ^ (k - 2) : ℕ) : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) := by ring
      rw [htarget] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
      unfold aSeq
      have hnk0 : n - k ≠ 0 := by omega
      simp only [hnk0, ↓reduceIte]
      have hnkpow_ne : (((n - k) ^ (n - k - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      field_simp)
  -- Right half: 1 ≤ j ≤ n - 1 - n / 2 (with k = n - j) → aInf - 1
  have hright := tendsto_half_sum
    (f := fun n j => (n.choose (n - j) : ℝ) * (((n - j) ^ (n - j - 2) : ℕ) : ℝ) *
      (A j : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ))
    (g := fun j => (A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ))
    (C := 3 * M) (m := fun n => n - 1 - n / 2) (by positivity) hmR
    (by
      intro n j hj1 hjm
      have h2j : 2 * j ≤ n := by omega
      have hsub : n - (n - j) = j := by omega
      have hrew := hsym_eq n (n - j) (by omega) (by omega)
      rw [hsub] at hrew
      rw [hrew, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (peelK_nonneg _ _)) (aSeq_nonneg _))]
      calc ((n : ℝ) / ((n - j : ℕ) : ℝ)) * peelK n (n - j) * aSeq j
          ≤ (3 / (j : ℝ) ^ 2) * M := mul_le_mul (symKernel_le_right hj1 h2j) (hM j) (aSeq_nonneg j) (by positivity)
        _ = 3 * M / (j : ℝ) ^ 2 := by ring)
    (by
      intro j hj1
      have hlim := (tendsto_choose_pow_ratio j hj1).mul_const (A j : ℝ)
      have htarget : Real.exp (-(j : ℝ)) / (j.factorial : ℝ) * (A j : ℝ) =
          (A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ) := by ring
      rw [htarget] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 2)] with n hn
      rw [Nat.choose_symm (by omega)]
      ring)
  -- Assemble limits
  have htsumL : (∑' k : ℕ, aInf * ((((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) *
      Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ))) = aInf * L2 := by
    rw [tsum_mul_left]; rfl
  have htsumR : 1 + (∑' j : ℕ, (A (j + 1) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ)) = aInf := by
    rw [aInf, summable_A_exp.tsum_eq_zero_add]
    have hA0 : A 0 = 1 := by
      classical
      unfold A forestsFin
      have : Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic) = {⊥} := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext a; exact Fin.elim0 a
        · rintro rfl; intro v; exact Fin.elim0 v
      rw [this, Finset.card_singleton]
    simp [hA0]
  have hcomb := (tendsto_const_nhds (x := (1 : ℝ)).add hright.2).add hleft.2
  rw [htsumR, htsumL] at hcomb
  have htarget : aInf + aInf * L2 = aInf * (1 + L2) := by ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  rw [C_rec n]
  push_cast
  have hsplit1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  have hA0 : A 0 = 1 := by
    classical
    unfold A forestsFin
    have : Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic) = {⊥} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext a; exact Fin.elim0 a
      · rintro rfl; intro v; exact Fin.elim0 v
    rw [this, Finset.card_singleton]
  have hpos' : (n : ℝ) ^ (n - 2) ≠ 0 := by positivity
  rw [hsplit1, Finset.sum_insert hnotmem, Nat.choose_self, Nat.sub_self, hA0]
  simp only [Nat.cast_one, one_mul, mul_one, add_div, div_self hpos', Finset.sum_div]
  have hsplit2 : Finset.Icc 1 (n - 1) = Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit2, Finset.sum_union hdisj]
  have hreidx : ∑ k ∈ Finset.Icc (n / 2 + 1) (n - 1),
      (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (A (n - k) : ℝ) / (n : ℝ) ^ (n - 2) =
      ∑ j ∈ Finset.Icc 1 (n - 1 - n / 2),
      (n.choose (n - j) : ℝ) * (((n - j) ^ (n - j - 2) : ℕ) : ℝ) * (A j : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      have hsub : n - (n - k) = k := by omega
      rw [hsub]; push_cast; rfl
  rw [hreidx]
  have hleft_cast : ∑ k ∈ Finset.Icc 1 (n / 2),
      (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (A (n - k) : ℝ) / (n : ℝ) ^ (n - 2) =
      ∑ k ∈ Finset.Icc 1 (n / 2),
      (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) * (A (n - k) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl (fun k _ => by push_cast; rfl)
  rw [hleft_cast]
  have hreidx2 : ∑ j ∈ Finset.Icc 1 (n - 1 - n / 2),
      (n.choose (n - j) : ℝ) * (((n - j) ^ (n - j - 2) : ℕ) : ℝ) * (A j : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc 1 (n - 1 - n / 2),
      (n.choose (n - j) : ℝ) * ((n - j : ℕ) : ℝ) ^ (n - j - 2) * (A j : ℝ) / (n : ℝ) ^ (n - 2) := by
    refine Finset.sum_congr rfl (fun j _ => by push_cast; rfl)
  rw [← hreidx2]
  ring

private lemma tendsto_C_div_A :
    Tendsto (fun n : ℕ => (C n : ℝ) / (A n : ℝ)) atTop (𝓝 (1 + L2)) := by
  have ha_ne : aInf ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one aInf_ge_one)
  have hdiv := tendsto_C_scaled.div tendsto_aSeq ha_ne
  rw [mul_div_cancel_left₀ _ ha_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp only [Pi.div_apply, aSeq, hn0, ↓reduceIte]
  have hpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
  field_simp

/-- Cauchy product identity: `∑_{j ≥ 1} C(j) e^{-j} / j! = aInf * L2`. -/
private lemma tsum_C_exp_div_fac :
    (∑' j : ℕ, (C (j + 1) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ)) =
    aInf * L2 := by
  let u : ℕ → ℝ := fun r => if r = 0 then 0 else ((r ^ (r - 2) : ℕ) : ℝ) * Real.exp (-(r : ℝ)) / (r.factorial : ℝ)
  let v : ℕ → ℝ := fun m => (A m : ℝ) * Real.exp (-(m : ℝ)) / (m.factorial : ℝ)
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using summable_L2_term
  have hv_sum : Summable v := summable_A_exp
  have hu_tsum : ∑' r : ℕ, u r = L2 := by
    rw [hu_sum.tsum_eq_zero_add]
    simp [u, L2]
  have hv_tsum : ∑' m : ℕ, v m = aInf := rfl
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hu_sum.norm hv_sum.norm
  rw [hu_tsum, hv_tsum, mul_comm] at hcauchy
  have hanti : ∀ j : ℕ,
      (∑ p ∈ Finset.antidiagonal j, u p.1 * v p.2) =
      (C j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ) := by
    intro j
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r m => u r * v m) j]
    rcases j with _ | j'
    · have hC0 : C 0 = 0 := by rw [C_rec 0]; simp
      simp [u, hC0]
    · rw [Finset.sum_range_succ']
      simp only [u, ↓reduceIte, zero_mul, add_zero]
      rw [C_rec (j' + 1)]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      have hrew : ∑ k ∈ Finset.Icc 1 (j' + 1),
          ((j' + 1).choose k : ℝ) * (k : ℝ) ^ (k - 2) * (A (j' + 1 - k) : ℝ) *
          Real.exp (-((j' : ℝ) + 1)) / ((j' + 1).factorial : ℝ) =
          ∑ r ∈ Finset.range (j' + 1),
          ((j' + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r + 1 - 2) *
          (A (j' + 1 - (r + 1)) : ℝ) * Real.exp (-((j' : ℝ) + 1)) / ((j' + 1).factorial : ℝ) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1]
      rw [hrew]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr_le : r + 1 ≤ j' + 1 := by have := Finset.mem_range.mp hr; omega
      simp only [v]
      have hchoose : ((j' + 1).choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) *
          ((j' + 1 - (r + 1)).factorial : ℝ) = ((j' + 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr_le
      have hexp : Real.exp (-((r : ℝ) + 1)) * Real.exp (-((j' - r : ℕ) : ℝ)) =
          Real.exp (-((j' : ℝ) + 1)) := by
        rw [← Real.exp_add]
        congr 1
        have : ((r + 1 : ℕ) : ℝ) + ((j' - r : ℕ) : ℝ) = ((j' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (r + 1) + (j' - r) = j' + 1 by omega)
        push_cast at this
        linarith
      have h1 : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((j' - r).factorial : ℝ) ≠ 0 := by positivity
      have h3 : ((j' + 1).factorial : ℝ) ≠ 0 := by positivity
      have hsub1 : j' + 1 - (r + 1) = j' - r := by omega
      have hsub2 : r + 1 - 2 = r - 1 := by omega
      have hch_ne : ((j' + 1).choose (r + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hr_le))
      rw [hsub1, hsub2, ← hexp, ← hchoose]
      push_cast
      field_simp
  simp_rw [hanti] at hcauchy
  have hsumC : Summable (fun j : ℕ => (C j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ)) := by
    have hsum_anti := summable_sum_mul_antidiagonal_of_summable_mul
      (summable_mul_of_summable_norm hu_sum.norm hv_sum.norm)
    simpa [hanti] using hsum_anti
  rw [hsumC.tsum_eq_zero_add] at hcauchy
  have hC0 : C 0 = 0 := by rw [C_rec 0]; simp
  simp only [hC0, Nat.cast_zero, zero_mul, zero_div, zero_add] at hcauchy
  exact hcauchy.symm

/-- `C2 n / A n → 2 * L2 + L2^2` as `n → ∞`. -/
private lemma tendsto_C2_div_A :
    Tendsto (fun n : ℕ => (C2 n : ℝ) / (A n : ℝ)) atTop (𝓝 (2 * L2 + L2 ^ 2)) := by
  -- Boundedness of cScaled n := C n / n^(n-2)
  have hc_bdd : ∃ MC : ℝ, 0 < MC ∧ ∀ n : ℕ, 1 ≤ n → (C n : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ) ≤ MC := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp tendsto_C_scaled) 1 zero_lt_one
    let B : ℝ := max (|aInf * (1 + L2)| + 2)
      ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun m => (C m : ℝ) / ((m ^ (m - 2) : ℕ) : ℝ)))
    refine ⟨B, by positivity, fun n _ => ?_⟩
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (fun m => (C m : ℝ) / ((m ^ (m - 2) : ℕ) : ℝ))
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    · have h := hN n (by omega)
      rw [Real.dist_eq] at h
      have hle : (C n : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ) ≤ |aInf * (1 + L2)| + 1 := by
        have := (abs_lt.mp h).2
        have := le_abs_self (aInf * (1 + L2))
        linarith
      exact hle.trans (le_trans (by linarith) (le_max_left _ _))
  obtain ⟨MC, hMCpos, hMC⟩ := hc_bdd
  have hmL : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨2 * b, fun n hn => by omega⟩
  have hmR : Tendsto (fun n : ℕ => n - 1 - n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨2 * b + 4, fun n hn => by omega⟩
  have hsym_eq : ∀ n k : ℕ, 1 ≤ k → k ≤ n - 1 →
      (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) * (C (n - k) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ) =
      ((n : ℝ) / (k : ℝ)) * peelK n k * ((C (n - k) : ℝ) / (((n - k) ^ (n - k - 2) : ℕ) : ℝ)) := by
    intro n k hk1 hkn
    unfold peelK
    have hchoose : k * n.choose k = n * (n - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have ha : n - 1 + 1 = n := by omega
      have hb : k - 1 + 1 = k := by omega
      rw [ha, hb] at h; linarith
    have hchoose' : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast hchoose
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    have hnkpow_ne : (((n - k) ^ (n - k - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    field_simp
    nlinarith [hchoose']
  -- Left half: 1 ≤ k ≤ n / 2 → aInf * (1 + L2) * L2
  have hleft := tendsto_half_sum
    (f := fun n k => (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) * (C (n - k) : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ))
    (g := fun k => (aInf * (1 + L2)) * (((k ^ (k - 2) : ℕ) : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)))
    (C := 3 * MC) (m := fun n => n / 2) (by positivity) hmL
    (by
      intro n k hk1 hkm
      have h2k : 2 * k ≤ n := by omega
      rw [hsym_eq n k hk1 (by omega),
          abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (peelK_nonneg _ _)) (by positivity))]
      calc ((n : ℝ) / (k : ℝ)) * peelK n k * ((C (n - k) : ℝ) / (((n - k) ^ (n - k - 2) : ℕ) : ℝ))
          ≤ (3 / (k : ℝ) ^ 2) * MC :=
            mul_le_mul (symKernel_le_left hk1 h2k) (hMC (n - k) (by omega)) (by positivity) (by positivity)
        _ = 3 * MC / (k : ℝ) ^ 2 := by ring)
    (by
      intro k hk1
      have hlim1 := tendsto_choose_pow_ratio k hk1
      have hlim2 : Tendsto (fun n : ℕ => (C (n - k) : ℝ) / (((n - k) ^ (n - k - 2) : ℕ) : ℝ))
          atTop (𝓝 (aInf * (1 + L2))) :=
        tendsto_C_scaled.comp (tendsto_sub_atTop_nat k)
      have hcomb := (hlim1.mul_const ((k ^ (k - 2) : ℕ) : ℝ)).mul hlim2
      have htarget : Real.exp (-(k : ℝ)) / (k.factorial : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) * (aInf * (1 + L2)) =
          (aInf * (1 + L2)) * (((k ^ (k - 2) : ℕ) : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) := by ring
      rw [htarget] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
      have hnkpow_ne : (((n - k) ^ (n - k - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      field_simp)
  -- Right half: 1 ≤ j ≤ n - 1 - n / 2 → ∑_{j ≥ 1} C(j) e^{-j} / j! = aInf * L2
  have hright := tendsto_half_sum
    (f := fun n j => (n.choose (n - j) : ℝ) * (((n - j) ^ (n - j - 2) : ℕ) : ℝ) *
      (C j : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ))
    (g := fun j => (C j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ))
    (C := 3 * MC) (m := fun n => n - 1 - n / 2) (by positivity) hmR
    (by
      intro n j hj1 hjm
      have h2j : 2 * j ≤ n := by omega
      have hsub : n - (n - j) = j := by omega
      have hrew := hsym_eq n (n - j) (by omega) (by omega)
      rw [hsub] at hrew
      rw [hrew, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (peelK_nonneg _ _)) (by positivity))]
      calc ((n : ℝ) / ((n - j : ℕ) : ℝ)) * peelK n (n - j) * ((C j : ℝ) / ((j ^ (j - 2) : ℕ) : ℝ))
          ≤ (3 / (j : ℝ) ^ 2) * MC :=
            mul_le_mul (symKernel_le_right hj1 h2j) (hMC j hj1) (by positivity) (by positivity)
        _ = 3 * MC / (j : ℝ) ^ 2 := by ring)
    (by
      intro j hj1
      have hlim := (tendsto_choose_pow_ratio j hj1).mul_const (C j : ℝ)
      have htarget : Real.exp (-(j : ℝ)) / (j.factorial : ℝ) * (C j : ℝ) =
          (C j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ) := by ring
      rw [htarget] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 2)] with n hn
      rw [Nat.choose_symm (by omega)]; ring)
  have htsumL : (∑' k : ℕ, (aInf * (1 + L2)) * ((((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) *
      Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ))) = aInf * (1 + L2) * L2 := by
    rw [tsum_mul_left]; rfl
  have hC2_scaled : Tendsto (fun n : ℕ => (C2 n : ℝ) / ((n ^ (n - 2) : ℕ) : ℝ))
      atTop (𝓝 (aInf * (2 * L2 + L2 ^ 2))) := by
    have hcomb := hleft.2.add hright.2
    rw [htsumL, tsum_C_exp_div_fac] at hcomb
    have htarget : aInf * (1 + L2) * L2 + aInf * L2 = aInf * (2 * L2 + L2 ^ 2) := by ring
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    rw [C2_rec n]
    push_cast
    have hsplit1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    have hC0 : C 0 = 0 := by rw [C_rec 0]; simp
    rw [hsplit1, Finset.sum_insert hnotmem, Nat.sub_self, hC0]
    simp only [Nat.cast_zero, mul_zero, zero_add, Finset.sum_div]
    have hsplit2 : Finset.Icc 1 (n - 1) = Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit2, Finset.sum_union hdisj]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun k _ => by ring)) ?_
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      have hsub : n - (n - j) = j := by omega
      rw [hsub]
  have ha_ne : aInf ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one aInf_ge_one)
  have hdiv := hC2_scaled.div tendsto_aSeq ha_ne
  rw [mul_div_cancel_left₀ _ ha_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp only [Pi.div_apply, aSeq, hn0, ↓reduceIte]
  have hpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
  field_simp

/-- Degree-squared defect limit: `n * (5 - Dtot n / (n * A n)) → 11 + 11 * L2 - 6 * L3`. -/
private lemma tendsto_Dtot_defect :
    Tendsto (fun n : ℕ => (n : ℝ) * (5 - (Dtot n : ℝ) / ((n : ℝ) * (A n : ℝ))))
      atTop (𝓝 (11 + 11 * L2 - 6 * L3)) := by
  obtain ⟨M, hMpos, hM⟩ := aSeq_bounded
  have hmL : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨2 * b, fun n hn => by omega⟩
  have hmR : Tendsto (fun n : ℕ => n - 1 - n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨2 * b + 4, fun n hn => by omega⟩
  -- Left half: 1 ≤ k ≤ n / 2 → aInf * (11 * L2 - 6 * L3)
  have hleft := tendsto_half_sum
    (f := fun n k => (n : ℝ) * peelK n k * (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * aSeq (n - k))
    (g := fun k => aInf * (11 * (((k ^ (k - 2) : ℕ) : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) -
      6 * (((k ^ (k - 2) : ℕ) : ℝ) / (k : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ))))
    (C := 33 * M) (m := fun n => n / 2) (by positivity) hmL
    (by
      intro n k hk1 hkm
      have h2k : 2 * k ≤ n := by omega
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hcoef_nn : 0 ≤ 11 / (k : ℝ) - 6 / (k : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hcoef_le : 11 / (k : ℝ) - 6 / (k : ℝ) ^ 2 ≤ 11 / (k : ℝ) := by
        have : (0 : ℝ) ≤ 6 / (k : ℝ) ^ 2 := by positivity
        linarith
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (peelK_nonneg n k)) hcoef_nn) (aSeq_nonneg _))]
      calc (n : ℝ) * peelK n k * (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * aSeq (n - k)
          ≤ (n : ℝ) * peelK n k * (11 / (k : ℝ)) * M := by
            have h1 := mul_le_mul_of_nonneg_left hcoef_le (mul_nonneg (Nat.cast_nonneg n) (peelK_nonneg n k))
            exact mul_le_mul h1 (hM _) (aSeq_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (peelK_nonneg n k)) (by positivity))
        _ = 11 * (((n : ℝ) / (k : ℝ)) * peelK n k) * M := by ring
        _ ≤ 11 * (3 / (k : ℝ) ^ 2) * M := by
            gcongr; exact symKernel_le_left hk1 h2k
        _ = 33 * M / (k : ℝ) ^ 2 := by ring)
    (by
      intro k hk1
      have hlim1 := tendsto_choose_pow_ratio k hk1
      have hlim2 : Tendsto (fun n : ℕ => aSeq (n - k)) atTop (𝓝 aInf) :=
        tendsto_aSeq.comp (tendsto_sub_atTop_nat k)
      have hcomb := (hlim1.mul_const (((k ^ (k - 2) : ℕ) : ℝ) * (11 - 6 / (k : ℝ)))).mul hlim2
      have htarget : Real.exp (-(k : ℝ)) / (k.factorial : ℝ) *
          (((k ^ (k - 2) : ℕ) : ℝ) * (11 - 6 / (k : ℝ))) * aInf =
          aInf * (11 * (((k ^ (k - 2) : ℕ) : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) -
          6 * (((k ^ (k - 2) : ℕ) : ℝ) / (k : ℝ) * Real.exp (-(k : ℝ)) / (k.factorial : ℝ))) := by ring
      rw [htarget] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
      unfold peelK
      have hchoose : k * n.choose k = n * (n - 1).choose (k - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at h; linarith
      have hchoose' : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
        exact_mod_cast hchoose
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have hchoose_div : ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) / (n : ℝ) := by
        rw [eq_div_iff hn_ne]; linarith
      rw [hchoose_div]
      field_simp)
  -- Right half: 1 ≤ j ≤ n - 1 - n / 2 → 11 * (aInf - 1)
  have hright := tendsto_half_sum
    (f := fun n j => (n : ℝ) * peelK n (n - j) *
      (11 / ((n - j : ℕ) : ℝ) - 6 / ((n - j : ℕ) : ℝ) ^ 2) * aSeq j)
    (g := fun j => 11 * ((A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ)))
    (C := 33 * M) (m := fun n => n - 1 - n / 2) (by positivity) hmR
    (by
      intro n j hj1 hjm
      have h2j : 2 * j ≤ n := by omega
      have hnj_ge1 : (1 : ℝ) ≤ (n - j : ℕ) := by exact_mod_cast (show 1 ≤ n - j by omega)
      have hcoef_nn : 0 ≤ 11 / ((n - j : ℕ) : ℝ) - 6 / ((n - j : ℕ) : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hcoef_le : 11 / ((n - j : ℕ) : ℝ) - 6 / ((n - j : ℕ) : ℝ) ^ 2 ≤ 11 / ((n - j : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ 6 / ((n - j : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (peelK_nonneg n (n - j))) hcoef_nn) (aSeq_nonneg j))]
      calc (n : ℝ) * peelK n (n - j) * (11 / ((n - j : ℕ) : ℝ) - 6 / ((n - j : ℕ) : ℝ) ^ 2) * aSeq j
          ≤ (n : ℝ) * peelK n (n - j) * (11 / ((n - j : ℕ) : ℝ)) * M := by
            have h1 := mul_le_mul_of_nonneg_left hcoef_le (mul_nonneg (Nat.cast_nonneg n) (peelK_nonneg n (n - j)))
            exact mul_le_mul h1 (hM j) (aSeq_nonneg j)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (peelK_nonneg n (n - j))) (by positivity))
        _ = 11 * (((n : ℝ) / ((n - j : ℕ) : ℝ)) * peelK n (n - j)) * M := by ring
        _ ≤ 11 * (3 / (j : ℝ) ^ 2) * M := by gcongr; exact symKernel_le_right hj1 h2j
        _ = 33 * M / (j : ℝ) ^ 2 := by ring)
    (by
      intro j hj1
      have hlim1 := tendsto_choose_pow_ratio j hj1
      have hlim2 : Tendsto (fun n : ℕ => 11 - 6 / ((n - j : ℕ) : ℝ)) atTop (𝓝 11) := by
        have hdiv : Tendsto (fun n : ℕ => 6 / ((n - j : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat j))
        simpa using tendsto_const_nhds.sub hdiv
      have hcomb := (hlim1.mul hlim2).mul_const (A j : ℝ)
      have htarget : Real.exp (-(j : ℝ)) / (j.factorial : ℝ) * 11 * (A j : ℝ) =
          11 * ((A j : ℝ) * Real.exp (-(j : ℝ)) / (j.factorial : ℝ)) := by ring
      rw [htarget] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 2)] with n hn
      unfold peelK aSeq
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      have hsub : n - (n - j) = j := by omega
      rw [hsub]
      have hchoose : (n - j) * n.choose j = n * (n - 1).choose (n - j - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (n - j - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : n - j - 1 + 1 = n - j := by omega
        rw [ha, hb] at h
        rw [Nat.choose_symm (by omega)] at h; linarith
      have hchoose' : ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) =
          (n : ℝ) * ((n - 1).choose (n - j - 1) : ℝ) := by exact_mod_cast hchoose
      have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjpow_ne : ((j ^ (j - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have hchoose_div : ((n - 1).choose (n - j - 1) : ℝ) =
          ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) / (n : ℝ) := by
        rw [eq_div_iff hn_ne]; linarith
      rw [hchoose_div]
      field_simp)
  -- Evaluate the tsums
  have htsumL : (∑' k : ℕ, aInf * (11 * ((((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) *
      Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)) -
      6 * ((((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) *
      Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)))) =
      aInf * (11 * L2 - 6 * L3) := by
    rw [tsum_mul_left, Summable.tsum_sub (summable_L2_term.mul_left 11) (summable_L3_term.mul_left 6),
        tsum_mul_left, tsum_mul_left]
    rfl
  have htsumR : 11 + (∑' j : ℕ, 11 * ((A (j + 1) : ℝ) *
      Real.exp (-((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ))) = 11 * aInf := by
    rw [tsum_mul_left, aInf, summable_A_exp.tsum_eq_zero_add]
    have hA0 : A 0 = 1 := by
      classical
      unfold A forestsFin
      have : Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic) = {⊥} := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext a; exact Fin.elim0 a
        · rintro rfl; intro v; exact Fin.elim0 v
      rw [this, Finset.card_singleton]
    simp [hA0]; ring
  have hhead : Tendsto (fun n : ℕ => (11 : ℝ) - 6 / (n : ℝ)) atTop (𝓝 11) := by
    have hdiv : Tendsto (fun n : ℕ => (6 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hdiv
  have hscaled : Tendsto (fun n : ℕ =>
      (n : ℝ) * (5 * (A n : ℝ) - (Dtot n : ℝ) / (n : ℝ)) / ((n ^ (n - 2) : ℕ) : ℝ))
      atTop (𝓝 (aInf * (11 + 11 * L2 - 6 * L3))) := by
    have hcomb := (hhead.add hright.2).add hleft.2
    rw [htsumR, htsumL] at hcomb
    have htarget : 11 * aInf + aInf * (11 * L2 - 6 * L3) = aInf * (11 + 11 * L2 - 6 * L3) := by ring
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    have hdiff : 5 * (A n : ℝ) - (Dtot n : ℝ) / (n : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, ((n - 1).choose (k - 1) : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
        (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * (A (n - k) : ℝ) := by
      rw [Dtot_rec (by omega), mul_div_cancel_left₀ _ hn_ne, A_rec (by omega)]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hdiff, Finset.mul_sum, Finset.sum_div]
    have hsplit1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    have hA0 : A 0 = 1 := by
      classical
      unfold A forestsFin
      have : Finset.univ.filter (fun F : SimpleGraph (Fin 0) => F.IsAcyclic) = {⊥} := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext a; exact Fin.elim0 a
        · rintro rfl; intro v; exact Fin.elim0 v
      rw [this, Finset.card_singleton]
    rw [hsplit1, Finset.sum_insert hnotmem, Nat.choose_self, Nat.sub_self, hA0]
    simp only [Nat.cast_one, one_mul, mul_one]
    have hterm_n : (n : ℝ) * (((n ^ (n - 2) : ℕ) : ℝ) * (11 / (n : ℝ) - 6 / (n : ℝ) ^ 2)) /
        ((n ^ (n - 2) : ℕ) : ℝ) = 11 - 6 / (n : ℝ) := by
      field_simp
    rw [hterm_n]
    have hsplit2 : Finset.Icc 1 (n - 1) = Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit2, Finset.sum_union hdisj]
    have hrew_k : ∀ k ∈ Finset.Icc 1 (n - 1),
        (n : ℝ) * (((n - 1).choose (k - 1) : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
        (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * (A (n - k) : ℝ)) / ((n ^ (n - 2) : ℕ) : ℝ) =
        (n : ℝ) * peelK n k * (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * aSeq (n - k) := by
      intro k hk
      unfold peelK aSeq
      have hnk0 : n - k ≠ 0 := by have := (Finset.mem_Icc.mp hk).2; omega
      simp only [hnk0, ↓reduceIte]
      have hnkpow_ne : (((n - k) ^ (n - k - 2) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      field_simp
    have hL : ∑ k ∈ Finset.Icc 1 (n / 2),
        (n : ℝ) * (((n - 1).choose (k - 1) : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
        (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * (A (n - k) : ℝ)) / ((n ^ (n - 2) : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (n / 2), (n : ℝ) * peelK n k * (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * aSeq (n - k) :=
      Finset.sum_congr rfl (fun k hk => hrew_k k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩))
    have hR : ∑ k ∈ Finset.Icc (n / 2 + 1) (n - 1),
        (n : ℝ) * (((n - 1).choose (k - 1) : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
        (11 / (k : ℝ) - 6 / (k : ℝ) ^ 2) * (A (n - k) : ℝ)) / ((n ^ (n - 2) : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 (n - 1 - n / 2),
        (n : ℝ) * peelK n (n - j) * (11 / ((n - j : ℕ) : ℝ) - 6 / ((n - j : ℕ) : ℝ) ^ 2) * aSeq j := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hsub : n - (n - k) = k := by omega
        rw [hrew_k k (Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩), hsub]
    rw [hL, hR]; ring
  have ha_ne : aInf ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one aInf_ge_one)
  have hdiv := hscaled.div tendsto_aSeq ha_ne
  rw [mul_div_cancel_left₀ _ ha_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp only [Pi.div_apply, aSeq, hn0, ↓reduceIte]
  have hA_ne : (A n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by omega)) (A_ge_cayley hn)))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : ((n ^ (n - 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
  field_simp

/-- Strict positivity of `2 * L3 - L2`: `2 * L3 - L2 > 0`. -/
private lemma two_mul_L3_sub_L2_pos : 0 < 2 * L3 - L2 := by
  let t : ℕ → ℝ := fun k => (((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) *
    Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)
  have ht_sum : Summable t := summable_L3_term
  have hkt_sum : Summable (fun k => ((k + 1 : ℕ) : ℝ) * t k) := by
    have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * t k) =
        (fun k : ℕ => (((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) *
          Real.exp (-((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)) := by
      ext k; simp only [t]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [heq]; exact summable_L2_term
  have hdiff_eq : 2 * L3 - L2 = ∑' k : ℕ, (2 - ((k + 1 : ℕ) : ℝ)) * t k := by
    have hL2 : L2 = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * t k := by
      refine tsum_congr (fun k => by
        simp only [t]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp)
    rw [hL2, L3, ← tsum_mul_left, ← Summable.tsum_sub (ht_sum.mul_left 2) hkt_sum]
    refine tsum_congr (fun k => by ring)
  have hdiff_sum : Summable (fun k : ℕ => (2 - ((k + 1 : ℕ) : ℝ)) * t k) := by
    have heq : (fun k : ℕ => (2 - ((k + 1 : ℕ) : ℝ)) * t k) =
        fun k => 2 * t k - ((k + 1 : ℕ) : ℝ) * t k := by ext k; ring
    rw [heq]; exact (ht_sum.mul_left 2).sub hkt_sum
  rw [hdiff_eq, hdiff_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hdiff_sum).tsum_eq_zero_add]
  -- k = 0 gives (2 - 1) * t 0 = e^(-1), k = 1 gives (2 - 2) * t 1 = 0
  have ht0 : (2 - ((0 + 1 : ℕ) : ℝ)) * t 0 = Real.exp (-1) := by
    simp [t]; norm_num
  have ht1 : (2 - ((0 + 1 + 1 : ℕ) : ℝ)) * t (0 + 1) = 0 := by
    norm_num
  rw [ht0, ht1, zero_add]
  -- Tail: for m ≥ 0 (so k = m + 3 ≥ 3), (k - 2) * t (m + 2) ≤ (4 / 11) * (1 / ((m + 2) * (m + 3)))
  have htail_bound : ∀ m : ℕ,
      (((m + 2 + 1 : ℕ) : ℝ) - 2) * t (m + 2) ≤
      (4 / 11 : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ)) := by
    intro m
    let k : ℕ := m + 3
    have hk3 : 3 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    -- e^k ≥ k^(k-1)/(k-1)! + k^k/k! + k^(k+1)/(k+1)! ≥ (11/4) * k^k / k!
    have hexp_ge : (11 / 4 : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤ Real.exp (k : ℝ) := by
      have hsum_le := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 2)
      have hsub : ({k - 1, k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]; omega
      have h3 : ∑ i ∈ ({k - 1, k, k + 1} : Finset ℕ), (k : ℝ) ^ i / (i.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (k + 2), (k : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
          Finset.sum_singleton] at h3
      have hterm1 : (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) = (k : ℝ) ^ k / (k.factorial : ℝ) := by
        have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hpow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hfac, hpow]
        have : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp
      have hterm3 : (k : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
          ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [pow_succ, Nat.factorial_succ]; push_cast
        have : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      have hfrac : (3 / 4 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        linarith
      rw [hterm1, hterm3] at h3
      have hnn : (0 : ℝ) ≤ (k : ℝ) ^ k / (k.factorial : ℝ) := by positivity
      nlinarith
    have ht_eq : t (m + 2) = (k : ℝ) ^ k / ((k : ℝ) ^ 3 * (k.factorial : ℝ) * Real.exp (k : ℝ)) := by
      simp only [t]
      have hk_eq : m + 2 + 1 = k := by omega
      rw [hk_eq, pow_sub_two_cast (by omega), Real.exp_neg]
      field_simp
    have hstep1 : ((k : ℝ) - 2) * t (m + 2) ≤ (4 / 11 : ℝ) * (((k : ℝ) - 2) / (k : ℝ) ^ 3) := by
      rw [ht_eq]
      have hk_ge2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        linarith
      have hinv : (k : ℝ) ^ k / ((k.factorial : ℝ) * Real.exp (k : ℝ)) ≤ 4 / 11 := by
        rw [div_le_iff₀ (by positivity)]
        have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hfac_pos)
        have hmul : (k.factorial : ℝ) * ((11 / 4 : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ))) =
            (11 / 4 : ℝ) * (k : ℝ) ^ k := by field_simp
        rw [hmul] at this; linarith
      calc ((k : ℝ) - 2) * ((k : ℝ) ^ k / ((k : ℝ) ^ 3 * (k.factorial : ℝ) * Real.exp (k : ℝ)))
          = ((k : ℝ) ^ k / ((k.factorial : ℝ) * Real.exp (k : ℝ))) * (((k : ℝ) - 2) / (k : ℝ) ^ 3) := by ring
        _ ≤ (4 / 11 : ℝ) * (((k : ℝ) - 2) / (k : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
    have hstep2 : ((k : ℝ) - 2) / (k : ℝ) ^ 3 ≤ 1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ) := by
      have hm2 : ((m + 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have : m + 2 + 1 = k := by omega
        have : ((m + 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
        linarith
      have hm3 : ((m + 3 : ℕ) : ℝ) = (k : ℝ) := rfl
      have hk3_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      rw [hm2, hm3, div_sub_div _ _ (by linarith) (ne_of_gt hk_pos)]
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    have hk_eq : ((m + 2 + 1 : ℕ) : ℝ) = (k : ℝ) := by congr 1
    rw [hk_eq]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
  -- Sum the telescoping upper bound: ∑_{m ≥ 0} (1/(m+2) - 1/(m+3)) = 1/2
  have htele : HasSum (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ)) (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      rw [sub_nonneg]; gcongr; norm_num)]
    have hpar : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((1 : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ)) =
        1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    simp_rw [hpar]
    have hdiv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa using tendsto_const_nhds.sub hdiv
  have htail_le : ∑' m : ℕ, (((m + 2 + 1 : ℕ) : ℝ) - 2) * t (m + 2) ≤ 2 / 11 := by
    have hsum_neg : Summable (fun m : ℕ => (((m + 2 + 1 : ℕ) : ℝ) - 2) * t (m + 2)) := by
      have h := (summable_nat_add_iff 2).mpr hdiff_sum
      have hneg : (fun m : ℕ => (((m + 2 + 1 : ℕ) : ℝ) - 2) * t (m + 2)) =
          fun m => -((2 - ((m + 2 + 1 : ℕ) : ℝ)) * t (m + 2)) := by ext m; ring
      rw [hneg]; exact h.neg
    calc ∑' m : ℕ, (((m + 2 + 1 : ℕ) : ℝ) - 2) * t (m + 2)
        ≤ ∑' m : ℕ, (4 / 11 : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ)) :=
          Summable.tsum_le_tsum htail_bound hsum_neg (htele.summable.mul_left _)
      _ = (4 / 11 : ℝ) * (1 / 2) := by rw [tsum_mul_left, htele.tsum_eq]
      _ = 2 / 11 := by norm_num
  have htsum_neg : (∑' m : ℕ, (2 - ((m + 1 + 1 + 1 : ℕ) : ℝ)) * t (m + 1 + 1)) =
      -(∑' m : ℕ, (((m + 2 + 1 : ℕ) : ℝ) - 2) * t (m + 2)) := by
    rw [← tsum_neg]
    congr 1; ext m; ring
  rw [htsum_neg]
  have hexp_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  linarith

/-- Adjacent edges satisfy negative association for all sufficiently large `n`. -/
private lemma eventually_adj_le :
    ∀ᶠ n : ℕ in atTop, ∀ hn2 : 2 ≤ n, ∀ hn3 : 3 ≤ n,
      Nadj_cnt n hn3 * A n ≤ Ne_cnt n hn2 * Ne_cnt n hn2 := by
  have hC_div_nA : Tendsto (fun n : ℕ => (C n : ℝ) / ((n : ℝ) * (A n : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_C_div_A.div_atTop tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    ring
  have hD_div_nA : Tendsto (fun n : ℕ => (Dtot n : ℝ) / ((n : ℝ) * (A n : ℝ))) atTop (𝓝 5) := by
    have h := tendsto_Dtot_defect.div_atTop tendsto_natCast_atTop_atTop
    have h5 := tendsto_const_nhds (x := (5 : ℝ)).sub h
    rw [sub_zero] at h5
    refine h5.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  have hLHS : Tendsto (fun n : ℕ =>
      4 * ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 * (1 - (C n : ℝ) / ((n : ℝ) * (A n : ℝ))) ^ 2 -
      ((n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) *
      ((Dtot n : ℝ) / ((n : ℝ) * (A n : ℝ)) - 2 * (1 - (C n : ℝ) / ((n : ℝ) * (A n : ℝ)))))
      atTop (𝓝 1) := by
    have hr1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h := tendsto_const_nhds (x := (1 : ℝ)).div
        (tendsto_const_nhds (x := (1 : ℝ)).sub hdiv) (by norm_num)
      rw [sub_zero, div_one] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Pi.div_apply]
      field_simp
    have hr2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h := tendsto_const_nhds (x := (1 : ℝ)).div
        (tendsto_const_nhds (x := (1 : ℝ)).sub hdiv) (by norm_num)
      rw [sub_zero, div_one] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Pi.div_apply]
      field_simp
    have h1 := ((tendsto_const_nhds (x := (4 : ℝ)).mul (hr1.pow 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ)).sub hC_div_nA).pow 2))
    have h2 := ((hr1.mul hr2).mul (hD_div_nA.sub
      (tendsto_const_nhds (x := (2 : ℝ)).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hC_div_nA))))
    have hsub := h1.sub h2
    have heq : (4 : ℝ) * 1 ^ 2 * (1 - 0) ^ 2 - 1 * 1 * (5 - 2 * (1 - 0)) = 1 := by norm_num
    rw [heq] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn3_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  filter_upwards [hLHS.eventually (lt_mem_nhds zero_lt_one), Filter.eventually_ge_atTop 4] with n hpos hn4
  intro hn2 hn3
  have hA_pos : (0 : ℝ) < A n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by omega)) (A_ge_cayley (by omega)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have h1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hM1 : (M1 n : ℝ) = (n : ℝ) * (A n : ℝ) - (C n : ℝ) := by
    have h : (M1 n : ℝ) + (C n : ℝ) = (n : ℝ) * (A n : ℝ) := by exact_mod_cast M1_add_C_eq n
    linarith
  have hNe : (Ne_cnt n hn2 : ℝ) = 2 * (M1 n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h := double_count_single hn2
    have h' : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Ne_cnt n hn2 : ℝ) = 2 * (M1 n : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h'
    rw [eq_div_iff (by positivity)]; linarith
  have hNadj : (Nadj_cnt n hn3 : ℝ) = ((Dtot n : ℝ) - 2 * (M1 n : ℝ)) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    have h := double_count_adj hn3
    have h' : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (Nadj_cnt n hn3 : ℝ) +
        2 * (M1 n : ℝ) = (Dtot n : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_ofNat] at h'
    rw [eq_div_iff (by positivity)]; linarith
  suffices hreal : (Nadj_cnt n hn3 : ℝ) * (A n : ℝ) ≤ (Ne_cnt n hn2 : ℝ) * (Ne_cnt n hn2 : ℝ) by
    exact_mod_cast hreal
  have hident : (Ne_cnt n hn2 : ℝ) * (Ne_cnt n hn2 : ℝ) - (Nadj_cnt n hn3 : ℝ) * (A n : ℝ) =
      ((A n : ℝ) ^ 2 / (n : ℝ) ^ 2) *
      (4 * ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 * (1 - (C n : ℝ) / ((n : ℝ) * (A n : ℝ))) ^ 2 -
      ((n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) *
      ((Dtot n : ℝ) / ((n : ℝ) * (A n : ℝ)) - 2 * (1 - (C n : ℝ) / ((n : ℝ) * (A n : ℝ))))) := by
    rw [hNe, hNadj, hM1]
    field_simp
    ring
  have hdiff_nn : 0 ≤ (Ne_cnt n hn2 : ℝ) * (Ne_cnt n hn2 : ℝ) - (Nadj_cnt n hn3 : ℝ) * (A n : ℝ) := by
    rw [hident]
    exact mul_nonneg (by positivity) (le_of_lt hpos)
  linarith

/-- Disjoint edges satisfy negative association for all sufficiently large `n`. -/
private lemma eventually_dis_le :
    ∀ᶠ n : ℕ in atTop, ∀ hn2 : 2 ≤ n, ∀ hn4 : 4 ≤ n,
      Ndis_cnt n hn4 * A n ≤ Ne_cnt n hn2 * Ne_cnt n hn2 := by
  let x : ℕ → ℝ := fun n => (C n : ℝ) / (A n : ℝ)
  let y : ℕ → ℝ := fun n => (C2 n : ℝ) / (A n : ℝ)
  let z : ℕ → ℝ := fun n => (n : ℝ) * (5 - (Dtot n : ℝ) / ((n : ℝ) * (A n : ℝ)))
  have hx : Tendsto x atTop (𝓝 (1 + L2)) := tendsto_C_div_A
  have hy : Tendsto y atTop (𝓝 (2 * L2 + L2 ^ 2)) := tendsto_C2_div_A
  have hz : Tendsto z atTop (𝓝 (11 + 11 * L2 - 6 * L3)) := tendsto_Dtot_defect
  have hlead : Tendsto (fun n => x n ^ 2 + 8 * x n + 2 - y n - z n)
      atTop (𝓝 (3 * (2 * L3 - L2))) := by
    have h := ((((hx.pow 2).add (tendsto_const_nhds (x := (8 : ℝ)).mul hx)).add
      (tendsto_const_nhds (x := (2 : ℝ)))).sub hy).sub hz
    convert h using 2
    ring
  have hmid : Tendsto (fun n => (-5 * x n ^ 2 - 12 * x n + y n + z n) / (n : ℝ)) atTop (𝓝 0) := by
    have hnum := ((((tendsto_const_nhds (x := (-5 : ℝ)).mul (hx.pow 2)).sub
      (tendsto_const_nhds (x := (12 : ℝ)).mul hx)).add hy).add hz)
    exact hnum.div_atTop tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n => 6 * x n ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hnum := tendsto_const_nhds (x := (6 : ℝ)).mul (hx.pow 2)
    have hden : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact hnum.div_atTop hden
  have htot : Tendsto (fun n =>
      (x n ^ 2 + 8 * x n + 2 - y n - z n) +
      (-5 * x n ^ 2 - 12 * x n + y n + z n) / (n : ℝ) +
      6 * x n ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 (3 * (2 * L3 - L2))) := by
    simpa using (hlead.add hmid).add hlow
  have hpos_lim : 0 < 3 * (2 * L3 - L2) := by linarith [two_mul_L3_sub_L2_pos]
  filter_upwards [htot.eventually (lt_mem_nhds hpos_lim), Filter.eventually_ge_atTop 5] with n hpos hn5
  intro hn2 hn4
  have hA_pos : (0 : ℝ) < A n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by omega)) (A_ge_cayley (by omega)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn5_r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have h1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hM1 : (M1 n : ℝ) = (A n : ℝ) * ((n : ℝ) - x n) := by
    have h : (M1 n : ℝ) + (C n : ℝ) = (n : ℝ) * (A n : ℝ) := by exact_mod_cast M1_add_C_eq n
    have hA_ne : (A n : ℝ) ≠ 0 := ne_of_gt hA_pos
    simp only [x]; field_simp; linarith
  have hM2 : (M2 n : ℝ) = (A n : ℝ) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x n + y n + x n) := by
    have h : (M2 n : ℝ) + 2 * (n : ℝ) * (C n : ℝ) = (n : ℝ) ^ 2 * (A n : ℝ) + (C2 n : ℝ) + (C n : ℝ) := by
      exact_mod_cast M2_add_eq n
    have hA_ne : (A n : ℝ) ≠ 0 := ne_of_gt hA_pos
    simp only [x, y]; field_simp; linarith
  have hD : (Dtot n : ℝ) = (A n : ℝ) * (5 * (n : ℝ) - z n) := by
    have hA_ne : (A n : ℝ) ≠ 0 := ne_of_gt hA_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    simp only [z]; field_simp; ring
  have hNe : (Ne_cnt n hn2 : ℝ) = 2 * (M1 n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h := double_count_single hn2
    have h' : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Ne_cnt n hn2 : ℝ) = 2 * (M1 n : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h'
    rw [eq_div_iff (by positivity)]; linarith
  have hNdis : (Ndis_cnt n hn4 : ℝ) = (4 * (M2 n : ℝ) + 4 * (M1 n : ℝ) - 4 * (Dtot n : ℝ)) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have h := double_count_dis hn4
    have h' : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) *
        (Ndis_cnt n hn4 : ℝ) + 4 * (Dtot n : ℝ) = 4 * (M2 n : ℝ) + 4 * (M1 n : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_ofNat,
        Nat.cast_sub (by omega), Nat.cast_ofNat] at h'
    rw [eq_div_iff (by positivity)]; linarith
  suffices hreal : (Ndis_cnt n hn4 : ℝ) * (A n : ℝ) ≤ (Ne_cnt n hn2 : ℝ) * (Ne_cnt n hn2 : ℝ) by
    exact_mod_cast hreal
  have hident : (Ne_cnt n hn2 : ℝ) * (Ne_cnt n hn2 : ℝ) - (Ndis_cnt n hn4 : ℝ) * (A n : ℝ) =
      (4 * (A n : ℝ) ^ 2 / (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
      ((x n ^ 2 + 8 * x n + 2 - y n - z n) +
       (-5 * x n ^ 2 - 12 * x n + y n + z n) / (n : ℝ) +
       6 * x n ^ 2 / (n : ℝ) ^ 2) := by
    rw [hNe, hNdis, hM1, hM2, hD]
    field_simp
    ring
  have hdiff_nn : 0 ≤ (Ne_cnt n hn2 : ℝ) * (Ne_cnt n hn2 : ℝ) - (Ndis_cnt n hn4 : ℝ) * (A n : ℝ) := by
    rw [hident]
    exact mul_nonneg (by positivity) (le_of_lt hpos)
  linarith

end Asymptotics

/-- The conjecture holds for the complete graph $K_n$ for all large $n$ [St11]. -/
theorem uniform_forests_negative_association.variants.complete :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ e f : Sym2 (Fin n), e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet →
      f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet → e ≠ f →
      numForests (⊤ : SimpleGraph (Fin n)) {e, f} * numForests (⊤ : SimpleGraph (Fin n)) ∅ ≤
        numForests (⊤ : SimpleGraph (Fin n)) {e} * numForests (⊤ : SimpleGraph (Fin n)) {f} := by
  filter_upwards [eventually_adj_le, eventually_dis_le, Filter.eventually_ge_atTop 4] with n hadj hdis hn4
  intro e f he hf hef
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  induction e using Sym2.ind with | _ a b =>
  induction f using Sym2.ind with | _ c d =>
  have hab : a ≠ b := by
    simpa [SimpleGraph.mem_edgeSet] using he
  have hcd : c ≠ d := by
    simpa [SimpleGraph.mem_edgeSet] using hf
  have hsingle_e : numForests (⊤ : SimpleGraph (Fin n)) {s(a, b)} = Ne_cnt n hn2 :=
    numForests_single_eq hab (by simp [Fin.ext_iff])
  have hsingle_f : numForests (⊤ : SimpleGraph (Fin n)) {s(c, d)} = Ne_cnt n hn2 :=
    numForests_single_eq hcd (by simp [Fin.ext_iff])
  rw [numForests_empty_eq_A, hsingle_e, hsingle_f]
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hef (by subst h; rfl)
    rw [show numForests (⊤ : SimpleGraph (Fin n)) {s(a, b), s(a, d)} = Nadj_cnt n hn3 from
      numForests_adj_eq hab hcd hbd (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    exact hadj hn2 hn3
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => hef (by subst h; exact Sym2.eq_swap)
      have hsym : ({s(a, b), s(c, a)} : Set (Sym2 (Fin n))) = {s(a, b), s(a, c)} := by
        rw [Sym2.eq_swap (a := c) (b := a)]
      rw [hsym, show numForests (⊤ : SimpleGraph (Fin n)) {s(a, b), s(a, c)} = Nadj_cnt n hn3 from
        numForests_adj_eq hab hcd.symm hbc (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      exact hadj hn2 hn3
    · by_cases hbc : b = c
      · subst hbc
        have hsym : ({s(a, b), s(b, d)} : Set (Sym2 (Fin n))) = {s(b, a), s(b, d)} := by
          rw [Sym2.eq_swap (a := a) (b := b)]
        rw [hsym, show numForests (⊤ : SimpleGraph (Fin n)) {s(b, a), s(b, d)} = Nadj_cnt n hn3 from
          numForests_adj_eq hab.symm hcd had (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        exact hadj hn2 hn3
      · by_cases hbd : b = d
        · subst hbd
          have hsym : ({s(a, b), s(c, b)} : Set (Sym2 (Fin n))) = {s(b, a), s(b, c)} := by
            rw [Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := c) (b := b)]
          rw [hsym, show numForests (⊤ : SimpleGraph (Fin n)) {s(b, a), s(b, c)} = Nadj_cnt n hn3 from
            numForests_adj_eq hab.symm hcd.symm hac (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
          exact hadj hn2 hn3
        · rw [show numForests (⊤ : SimpleGraph (Fin n)) {s(a, b), s(c, d)} = Ndis_cnt n hn4 from
            numForests_dis_eq hab hac had hbc hbd hcd
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
          exact hdis hn2 hn4

end UniformForests
