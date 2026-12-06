module

public import KriesellMinimallyTough.ChallengeDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card

/-!
# Core Definitions and Component Lemmas for Minimally Unit-Tough Graphs

This module defines connected-component counts after vertex deletion (`compCount`), unit-toughness
(`IsUnitTough`), minimal unit-toughness (`IsMinimallyUnitTough`), and toughness-critical cuts
(`IsCriticalCut`), together with reusable component-counting lemmas, existence of critical cuts,
and the open-neighborhood bound for critical cuts.
-/

set_option autoImplicit false

@[expose] public section

namespace KriesellMinimallyTough

open SimpleGraph

section CoreDefs

variable {V : Type*}

/-- A vertex cut `cut` is toughness-critical for the edge between `u` and `v` if `cut` is nonempty,
avoids both endpoints, leaves `cut.card` components in `G`, leaves `cut.card + 1` components in
`G - uv`, and separates `u` from `v` in `G - uv`. -/
structure IsCriticalCut (G : SimpleGraph V) (u v : V) (cut : Finset V) : Prop where
  nonempty : cut.Nonempty
  left_not_mem : u ∉ cut
  right_not_mem : v ∉ cut
  comp_eq : compCount G cut = cut.card
  del_comp_eq : compCount (G.deleteEdges {s(u, v)}) cut = cut.card + 1
  separated :
    ¬ ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable
        ⟨u, left_not_mem⟩ ⟨v, right_not_mem⟩

lemma deleteEdges_singleton_adj {G : SimpleGraph V} {u v a b : V} :
    (G.deleteEdges {s(u, v)}).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  simp [SimpleGraph.deleteEdges_adj]

end CoreDefs

section ComponentTools

variable {V : Type*} [Fintype V]

/-- The vertex finset in `V` belonging to a connected component `comp` of `G - cut`. -/
noncomputable def compVerts (G : SimpleGraph V) (cut : Finset V)
    (comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent) : Finset V :=
  letI : DecidablePred fun v : V =>
      ∃ hv : v ∉ cut, (G.induce {w : V | w ∉ cut}).connectedComponentMk ⟨v, hv⟩ = comp :=
    Classical.decPred _
  Finset.univ.filter fun v =>
    ∃ hv : v ∉ cut, (G.induce {w : V | w ∉ cut}).connectedComponentMk ⟨v, hv⟩ = comp

lemma mem_compVerts_iff {G : SimpleGraph V} {cut : Finset V}
    {comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent} {v : V} :
    v ∈ compVerts G cut comp ↔
      ∃ hv : v ∉ cut, (G.induce {w : V | w ∉ cut}).connectedComponentMk ⟨v, hv⟩ = comp := by
  simp [compVerts]

lemma not_mem_cut_of_mem_compVerts {G : SimpleGraph V} {cut : Finset V}
    {comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent} {v : V}
    (hv : v ∈ compVerts G cut comp) : v ∉ cut :=
  (mem_compVerts_iff.mp hv).1

lemma compVerts_subset_sdiff [DecidableEq V] {G : SimpleGraph V} {cut : Finset V}
    (comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent) :
    compVerts G cut comp ⊆ Finset.univ \ cut := by
  intro v hv
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, not_mem_cut_of_mem_compVerts hv⟩

lemma compVerts_nonempty {G : SimpleGraph V} {cut : Finset V}
    (comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent) :
    (compVerts G cut comp).Nonempty := by
  obtain ⟨⟨v, hv⟩, hmem⟩ := comp.nonempty_supp
  refine ⟨v, mem_compVerts_iff.mpr ⟨hv, ?_⟩⟩
  simpa [ConnectedComponent.mem_supp_iff] using hmem

lemma card_compVerts_pos {G : SimpleGraph V} {cut : Finset V}
    (comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent) :
    0 < (compVerts G cut comp).card :=
  Finset.card_pos.mpr (compVerts_nonempty comp)

lemma disjoint_compVerts {G : SimpleGraph V} {cut : Finset V}
    {compA compB : (G.induce {v : V | v ∉ cut}).ConnectedComponent}
    (hne : compA ≠ compB) :
    Disjoint (compVerts G cut compA) (compVerts G cut compB) := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  rcases mem_compVerts_iff.mp hvA with ⟨_, hEqA⟩
  rcases mem_compVerts_iff.mp hvB with ⟨_, hEqB⟩
  exact hne (hEqA.symm.trans hEqB)

lemma comp_eq_of_adj_mem_compVerts {G : SimpleGraph V} {cut : Finset V}
    {compA compB : (G.induce {v : V | v ∉ cut}).ConnectedComponent}
    {u v : V} (hu : u ∈ compVerts G cut compA) (hv : v ∈ compVerts G cut compB)
    (hAdj : G.Adj u v) : compA = compB := by
  rcases mem_compVerts_iff.mp hu with ⟨_, hEqA⟩
  rcases mem_compVerts_iff.mp hv with ⟨_, hEqB⟩
  rw [← hEqA, ← hEqB]
  exact ConnectedComponent.eq.mpr (Adj.reachable (G := G.induce {w : V | w ∉ cut}) hAdj)

omit [Fintype V] in
lemma compCount_eq_fintype_card (G : SimpleGraph V) (cut : Finset V)
    [Fintype (G.induce {v : V | v ∉ cut}).ConnectedComponent] :
    compCount G cut = Fintype.card (G.induce {v : V | v ∉ cut}).ConnectedComponent :=
  Nat.card_eq_fintype_card

lemma biUnion_compVerts [DecidableEq V] (G : SimpleGraph V) (cut : Finset V)
    [Fintype (G.induce {v : V | v ∉ cut}).ConnectedComponent] :
    Finset.univ.biUnion (compVerts G cut) = Finset.univ \ cut := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_compVerts_iff]
  constructor
  · rintro ⟨_, hv, _⟩
    exact hv
  · intro hv
    exact ⟨(G.induce {w : V | w ∉ cut}).connectedComponentMk ⟨v, hv⟩, hv, rfl⟩

lemma sum_card_compVerts [DecidableEq V] (G : SimpleGraph V) (cut : Finset V)
    [Fintype (G.induce {v : V | v ∉ cut}).ConnectedComponent] :
    ∑ comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent, (compVerts G cut comp).card =
      Fintype.card V - cut.card := by
  have hDisj : Set.PairwiseDisjoint (↑(Finset.univ :
      Finset (G.induce {v : V | v ∉ cut}).ConnectedComponent)) (compVerts G cut) := by
    intro compA _ compB _ hne
    exact disjoint_compVerts hne
  rw [← Finset.card_biUnion hDisj, biUnion_compVerts, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ]

lemma compCount_le_card_sdiff (G : SimpleGraph V) (cut : Finset V) :
    compCount G cut ≤ Fintype.card V - cut.card := by
  classical
  rw [compCount_eq_fintype_card, ← sum_card_compVerts G cut]
  calc
    Fintype.card (G.induce {v : V | v ∉ cut}).ConnectedComponent
        = ∑ _comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent, 1 := by simp
    _ ≤ ∑ comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent,
          (compVerts G cut comp).card :=
        Finset.sum_le_sum fun comp _ => card_compVerts_pos comp

lemma card_le_of_critical_cut {G : SimpleGraph V} {u v : V} {cut : Finset V}
    (hCrit : IsCriticalCut G u v cut) :
    2 * cut.card + 1 ≤ Fintype.card V := by
  have hComp := compCount_le_card_sdiff (G.deleteEdges {s(u, v)}) cut
  rw [hCrit.del_comp_eq] at hComp
  have hCutLe : cut.card ≤ Fintype.card V := Finset.card_le_univ cut
  omega

lemma compCount_pos_of_nonempty_sdiff [DecidableEq V] (G : SimpleGraph V) {cut : Finset V}
    (hne : (Finset.univ \ cut).Nonempty) : 0 < compCount G cut := by
  classical
  rcases hne with ⟨v, hv⟩
  have hvNot : v ∉ cut := (Finset.mem_sdiff.mp hv).2
  rw [compCount_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr
    ⟨(G.induce {w : V | w ∉ cut}).connectedComponentMk ⟨v, hvNot⟩⟩

lemma neighborFinset_subset_compVerts_union_cut [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {cut : Finset V}
    {comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent} {v : V}
    (hv : v ∈ compVerts G cut comp) :
    G.neighborFinset v ⊆ (compVerts G cut comp).erase v ∪ cut := by
  intro w hw
  have hAdj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
  by_cases hwCut : w ∈ cut
  · exact Finset.mem_union_right _ hwCut
  · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hAdj.ne.symm, ?_⟩)
    rcases mem_compVerts_iff.mp hv with ⟨_, hEq⟩
    refine mem_compVerts_iff.mpr ⟨hwCut, ?_⟩
    rw [← hEq]
    exact ConnectedComponent.eq.mpr (Adj.reachable (G := G.induce {x : V | x ∉ cut}) hAdj.symm)

lemma degree_le_compVerts_add_cut [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {cut : Finset V} {comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent} {v : V}
    (hv : v ∈ compVerts G cut comp) :
    G.degree v ≤ (compVerts G cut comp).card - 1 + cut.card := by
  rw [← G.card_neighborFinset_eq_degree v]
  calc
    (G.neighborFinset v).card ≤ ((compVerts G cut comp).erase v ∪ cut).card :=
      Finset.card_le_card (neighborFinset_subset_compVerts_union_cut hv)
    _ ≤ ((compVerts G cut comp).erase v).card + cut.card := Finset.card_union_le _ _
    _ = (compVerts G cut comp).card - 1 + cut.card := by rw [Finset.card_erase_of_mem hv]

lemma degree_le_del_compVerts_add_cut_of_ne [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {cut : Finset V}
    {comp : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent} {x : V}
    (hx : x ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp)
    (hxu : x ≠ u) (hxv : x ≠ v) :
    G.degree x ≤ (compVerts (G.deleteEdges {s(u, v)}) cut comp).card - 1 + cut.card := by
  classical
  have hSub : G.neighborFinset x ⊆ (G.deleteEdges {s(u, v)}).neighborFinset x := by
    intro w hw
    rw [mem_neighborFinset] at hw ⊢
    rw [deleteEdges_singleton_adj]
    refine ⟨hw, ?_⟩
    intro hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxu rfl
    · exact hxv rfl
  calc
    G.degree x = (G.neighborFinset x).card := (G.card_neighborFinset_eq_degree x).symm
    _ ≤ ((G.deleteEdges {s(u, v)}).neighborFinset x).card := Finset.card_le_card hSub
    _ = (G.deleteEdges {s(u, v)}).degree x :=
        (G.deleteEdges {s(u, v)}).card_neighborFinset_eq_degree x
    _ ≤ (compVerts (G.deleteEdges {s(u, v)}) cut comp).card - 1 + cut.card :=
      degree_le_compVerts_add_cut hx

lemma degree_le_del_compVerts_add_cut_succ [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {cut : Finset V}
    {comp : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent} {x : V}
    (hx : x ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp) :
    G.degree x ≤ (compVerts (G.deleteEdges {s(u, v)}) cut comp).card - 1 + cut.card + 1 := by
  classical
  let extra : Finset V := if x = u then {v} else if x = v then {u} else ∅
  have hSub : G.neighborFinset x ⊆ (G.deleteEdges {s(u, v)}).neighborFinset x ∪ extra := by
    intro w hw
    rw [mem_neighborFinset] at hw
    by_cases hEq : s(x, w) = s(u, v)
    · refine Finset.mem_union_right _ ?_
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hxU, hwV⟩ | ⟨hxV, hwU⟩
      · simp [extra, hxU, hwV]
      · by_cases hvu : v = u
        · simp [extra, hxV, hwU, hvu]
        · simp [extra, hxV, hwU, hvu]
    · exact Finset.mem_union_left _
        ((mem_neighborFinset _ _ _).mpr (deleteEdges_singleton_adj.mpr ⟨hw, hEq⟩))
  have hExtra : extra.card ≤ 1 := by
    dsimp [extra]
    split_ifs <;> simp
  calc
    G.degree x = (G.neighborFinset x).card := (G.card_neighborFinset_eq_degree x).symm
    _ ≤ ((G.deleteEdges {s(u, v)}).neighborFinset x ∪ extra).card := Finset.card_le_card hSub
    _ ≤ ((G.deleteEdges {s(u, v)}).neighborFinset x).card + extra.card := Finset.card_union_le _ _
    _ ≤ (G.deleteEdges {s(u, v)}).degree x + 1 := by
        rw [(G.deleteEdges {s(u, v)}).card_neighborFinset_eq_degree x]
        omega
    _ ≤ (compVerts (G.deleteEdges {s(u, v)}) cut comp).card - 1 + cut.card + 1 := by
        have hDel := degree_le_compVerts_add_cut hx
        omega

/-- Adding edges never increases the number of connected components outside a cut. -/
lemma compCount_le_of_le {G H : SimpleGraph V} (hle : G ≤ H) (cut : Finset V) :
    compCount H cut ≤ compCount G cut := by
  unfold compCount
  exact ConnectedComponent.card_le_card_of_le (fun _ _ hAdj => hle hAdj)

omit [Fintype V] in
/-- If two graphs agree on all vertices outside `cut`, they have the same component count outside
`cut`. -/
lemma compCount_congr_outside {G H : SimpleGraph V} {cut : Finset V}
    (hAgree : ∀ a b : V, a ∉ cut → b ∉ cut → (G.Adj a b ↔ H.Adj a b)) :
    compCount G cut = compCount H cut := by
  have hEq : G.induce {v : V | v ∉ cut} = H.induce {v : V | v ∉ cut} := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact hAgree a b ha hb
  unfold compCount
  rw [hEq]

/-- Covering `{v | v ∉ cut}` by `{v | v ∉ cutLeft} ∪ {v | v ∉ cutRight}` gives a subadditive
component count bound. -/
lemma compCount_le_add_of_inter_subset [DecidableEq V] (G : SimpleGraph V)
    {cut cutLeft cutRight : Finset V}
    (hLeft : cut ⊆ cutLeft) (hRight : cut ⊆ cutRight)
    (hCover : cutLeft ∩ cutRight ⊆ cut) :
    compCount G cut ≤ compCount G cutLeft + compCount G cutRight := by
  classical
  let subLeft : {v : V | v ∉ cutLeft} ⊆ {v : V | v ∉ cut} := fun _ hv h => hv (hLeft h)
  let subRight : {v : V | v ∉ cutRight} ⊆ {v : V | v ∉ cut} := fun _ hv h => hv (hRight h)
  let homLeft : G.induce {v : V | v ∉ cutLeft} →g G.induce {v : V | v ∉ cut} :=
    ⟨fun x => ⟨x.1, subLeft x.2⟩, fun h => h⟩
  let homRight : G.induce {v : V | v ∉ cutRight} →g G.induce {v : V | v ∉ cut} :=
    ⟨fun x => ⟨x.1, subRight x.2⟩, fun h => h⟩
  let mapLeft : (G.induce {v : V | v ∉ cutLeft}).ConnectedComponent →
      (G.induce {v : V | v ∉ cut}).ConnectedComponent :=
    ConnectedComponent.map homLeft
  let mapRight : (G.induce {v : V | v ∉ cutRight}).ConnectedComponent →
      (G.induce {v : V | v ∉ cut}).ConnectedComponent :=
    ConnectedComponent.map homRight
  have hSurj : Function.Surjective (Sum.elim mapLeft mapRight) := by
    intro comp
    obtain ⟨⟨v, hv⟩, hmem⟩ := comp.nonempty_supp
    have hEq : (G.induce {w : V | w ∉ cut}).connectedComponentMk ⟨v, hv⟩ = comp := by
      simpa [ConnectedComponent.mem_supp_iff] using hmem
    by_cases hvLeft : v ∉ cutLeft
    · refine ⟨Sum.inl ((G.induce {w : V | w ∉ cutLeft}).connectedComponentMk ⟨v, hvLeft⟩), ?_⟩
      exact hEq
    · have hvRight : v ∉ cutRight := by
        intro hR
        exact hv (hCover (Finset.mem_inter.mpr ⟨Classical.not_not.mp hvLeft, hR⟩))
      refine ⟨Sum.inr ((G.induce {w : V | w ∉ cutRight}).connectedComponentMk ⟨v, hvRight⟩), ?_⟩
      exact hEq
  rw [compCount_eq_fintype_card, compCount_eq_fintype_card, compCount_eq_fintype_card,
    ← Fintype.card_sum]
  exact Fintype.card_le_of_surjective _ hSurj

/-- Removing vertices from a cut increases the number of connected components by at most the number
of restored vertices. -/
lemma compCount_le_add_sdiff [DecidableEq V] (G : SimpleGraph V)
    {cutSmall cutBig : Finset V} (hSub : cutSmall ⊆ cutBig) :
    compCount G cutSmall ≤ compCount G cutBig + (cutBig \ cutSmall).card := by
  let cutRest : Finset V := Finset.univ \ (cutBig \ cutSmall)
  have hRight : cutSmall ⊆ cutRest := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_sdiff.mp h).2 hv⟩
  have hCover : cutBig ∩ cutRest ⊆ cutSmall := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvBig, hvRest⟩
    have hvNotDiff : v ∉ cutBig \ cutSmall := (Finset.mem_sdiff.mp hvRest).2
    by_contra hvNotSmall
    exact hvNotDiff (Finset.mem_sdiff.mpr ⟨hvBig, hvNotSmall⟩)
  have hSplit := compCount_le_add_of_inter_subset G hSub hRight hCover
  have hRestCard : compCount G cutRest ≤ (cutBig \ cutSmall).card := by
    have hLe := compCount_le_card_sdiff G cutRest
    have hDiff : Fintype.card V - cutRest.card = (cutBig \ cutSmall).card := by
      have hC : cutRest.card = Fintype.card V - (cutBig \ cutSmall).card := by
        dsimp [cutRest]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hLeUniv : (cutBig \ cutSmall).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    omega
  omega

/-- Helper: a walk in `G - cut` starting in `partLeft` stays inside `partLeft` when `partLeft` and
`partRight` partition `univ \ cut` with no edges between them. -/
lemma walk_stays_in_part [DecidableEq V] {G : SimpleGraph V}
    {cut partLeft partRight : Finset V}
    (hUnion : partLeft ∪ partRight = Finset.univ \ cut)
    (hNoEdge : ∀ a ∈ partLeft, ∀ b ∈ partRight, ¬ G.Adj a b)
    {a b : {v : V // v ∉ cut}}
    (walk : (G.induce {v : V | v ∉ cut}).Walk a b)
    (ha : a.1 ∈ partLeft) :
    ∃ hb : b.1 ∈ partLeft,
      (G.induce {v : V | v ∉ Finset.univ \ partLeft}).Reachable
        ⟨a.1, by simp [ha]⟩ ⟨b.1, by simp [hb]⟩ := by
  induction walk with
  | nil =>
      exact ⟨ha, Reachable.refl _⟩
  | @cons x y z hAdj rest ih =>
      have hyMem : y.1 ∈ partLeft ∪ partRight := by
        rw [hUnion]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩
      have hyLeft : y.1 ∈ partLeft := by
        rcases Finset.mem_union.mp hyMem with hL | hR
        · exact hL
        · exact absurd hAdj (hNoEdge x.1 ha y.1 hR)
      rcases ih hyLeft with ⟨hzLeft, hReachYZ⟩
      have hAdjL :
          (G.induce {v : V | v ∉ Finset.univ \ partLeft}).Adj
            ⟨x.1, by simp [ha]⟩ ⟨y.1, by simp [hyLeft]⟩ := hAdj
      exact ⟨hzLeft, hAdjL.reachable.trans hReachYZ⟩

/-- If `Finset.univ \ cut` splits into two disjoint finsets `partLeft` and `partRight` with no
edges of `G` between them, then `compCount G cut` equals the sum of the component counts of the
two induced parts. -/
lemma compCount_eq_add_of_separated [DecidableEq V] (G : SimpleGraph V)
    {cut partLeft partRight : Finset V}
    (hUnion : partLeft ∪ partRight = Finset.univ \ cut)
    (hDisj : Disjoint partLeft partRight)
    (hNoEdge : ∀ a ∈ partLeft, ∀ b ∈ partRight, ¬ G.Adj a b) :
    compCount G cut =
      compCount G (Finset.univ \ partLeft) + compCount G (Finset.univ \ partRight) := by
  classical
  have hLeftSub : partLeft ⊆ Finset.univ \ cut := by
    rw [← hUnion]
    exact Finset.subset_union_left
  have hRightSub : partRight ⊆ Finset.univ \ cut := by
    rw [← hUnion]
    exact Finset.subset_union_right
  have hSubL : cut ⊆ Finset.univ \ partLeft := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hL => ?_⟩
    exact (Finset.mem_sdiff.mp (hLeftSub hL)).2 hv
  have hSubR : cut ⊆ Finset.univ \ partRight := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hR => ?_⟩
    exact (Finset.mem_sdiff.mp (hRightSub hR)).2 hv
  have hCover : (Finset.univ \ partLeft) ∩ (Finset.univ \ partRight) ⊆ cut := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvL, hvR⟩
    by_contra hvNotCut
    have hvMem : v ∈ partLeft ∪ partRight := by
      rw [hUnion]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNotCut⟩
    rcases Finset.mem_union.mp hvMem with hL | hR
    · exact (Finset.mem_sdiff.mp hvL).2 hL
    · exact (Finset.mem_sdiff.mp hvR).2 hR
  have hLe := compCount_le_add_of_inter_subset G hSubL hSubR hCover
  let incL : {v : V | v ∉ Finset.univ \ partLeft} ⊆ {v : V | v ∉ cut} :=
    fun _ hv h => hv (hSubL h)
  let incR : {v : V | v ∉ Finset.univ \ partRight} ⊆ {v : V | v ∉ cut} :=
    fun _ hv h => hv (hSubR h)
  let homL : G.induce {v : V | v ∉ Finset.univ \ partLeft} →g G.induce {v : V | v ∉ cut} :=
    ⟨fun x => ⟨x.1, incL x.2⟩, fun h => h⟩
  let homR : G.induce {v : V | v ∉ Finset.univ \ partRight} →g G.induce {v : V | v ∉ cut} :=
    ⟨fun x => ⟨x.1, incR x.2⟩, fun h => h⟩
  let mapL : (G.induce {v : V | v ∉ Finset.univ \ partLeft}).ConnectedComponent →
      (G.induce {v : V | v ∉ cut}).ConnectedComponent :=
    ConnectedComponent.map homL
  let mapR : (G.induce {v : V | v ∉ Finset.univ \ partRight}).ConnectedComponent →
      (G.induce {v : V | v ∉ cut}).ConnectedComponent :=
    ConnectedComponent.map homR
  have hUnionSymm : partRight ∪ partLeft = Finset.univ \ cut := by
    rw [Finset.union_comm, hUnion]
  have hNoEdgeSymm : ∀ a ∈ partRight, ∀ b ∈ partLeft, ¬ G.Adj a b :=
    fun a ha b hb hAdj => hNoEdge b hb a ha hAdj.symm
  have hInj : Function.Injective (Sum.elim mapL mapR) := by
    intro itemA itemB hEq
    cases itemA with
    | inl compA =>
      cases itemB with
      | inl compB =>
        congr 1
        obtain ⟨⟨a, ha⟩, hMemA⟩ := compA.nonempty_supp
        obtain ⟨⟨b, hb⟩, hMemB⟩ := compB.nonempty_supp
        have hEqA : (G.induce {v : V | v ∉ Finset.univ \ partLeft}).connectedComponentMk ⟨a, ha⟩ =
            compA := by simpa [ConnectedComponent.mem_supp_iff] using hMemA
        have hEqB : (G.induce {v : V | v ∉ Finset.univ \ partLeft}).connectedComponentMk ⟨b, hb⟩ =
            compB := by simpa [ConnectedComponent.mem_supp_iff] using hMemB
        rw [← hEqA, ← hEqB] at hEq ⊢
        have hReach : (G.induce {v : V | v ∉ cut}).Reachable ⟨a, incL ha⟩ ⟨b, incL hb⟩ :=
          ConnectedComponent.exact hEq
        have haL : a ∈ partLeft := by simpa using ha
        obtain ⟨walk⟩ := hReach
        rcases walk_stays_in_part hUnion hNoEdge walk haL with ⟨_, hReachL⟩
        exact ConnectedComponent.eq.mpr hReachL
      | inr compB =>
        exfalso
        obtain ⟨⟨a, ha⟩, hMemA⟩ := compA.nonempty_supp
        obtain ⟨⟨b, hb⟩, hMemB⟩ := compB.nonempty_supp
        have hEqA : (G.induce {v : V | v ∉ Finset.univ \ partLeft}).connectedComponentMk ⟨a, ha⟩ =
            compA := by simpa [ConnectedComponent.mem_supp_iff] using hMemA
        have hEqB : (G.induce {v : V | v ∉ Finset.univ \ partRight}).connectedComponentMk ⟨b, hb⟩ =
            compB := by simpa [ConnectedComponent.mem_supp_iff] using hMemB
        rw [← hEqA, ← hEqB] at hEq
        have hReach : (G.induce {v : V | v ∉ cut}).Reachable ⟨a, incL ha⟩ ⟨b, incR hb⟩ :=
          ConnectedComponent.exact hEq
        have haL : a ∈ partLeft := by simpa using ha
        have hbR : b ∈ partRight := by simpa using hb
        obtain ⟨walk⟩ := hReach
        rcases walk_stays_in_part hUnion hNoEdge walk haL with ⟨hbL, _⟩
        exact Finset.disjoint_left.mp hDisj hbL hbR
    | inr compA =>
      cases itemB with
      | inl compB =>
        exfalso
        obtain ⟨⟨a, ha⟩, hMemA⟩ := compA.nonempty_supp
        obtain ⟨⟨b, hb⟩, hMemB⟩ := compB.nonempty_supp
        have hEqA : (G.induce {v : V | v ∉ Finset.univ \ partRight}).connectedComponentMk ⟨a, ha⟩ =
            compA := by simpa [ConnectedComponent.mem_supp_iff] using hMemA
        have hEqB : (G.induce {v : V | v ∉ Finset.univ \ partLeft}).connectedComponentMk ⟨b, hb⟩ =
            compB := by simpa [ConnectedComponent.mem_supp_iff] using hMemB
        rw [← hEqA, ← hEqB] at hEq
        have hReach : (G.induce {v : V | v ∉ cut}).Reachable ⟨a, incR ha⟩ ⟨b, incL hb⟩ :=
          ConnectedComponent.exact hEq
        have haR : a ∈ partRight := by simpa using ha
        have hbL : b ∈ partLeft := by simpa using hb
        obtain ⟨walk⟩ := hReach
        rcases walk_stays_in_part hUnionSymm hNoEdgeSymm walk haR with ⟨hbR, _⟩
        exact Finset.disjoint_left.mp hDisj hbL hbR
      | inr compB =>
        congr 1
        obtain ⟨⟨a, ha⟩, hMemA⟩ := compA.nonempty_supp
        obtain ⟨⟨b, hb⟩, hMemB⟩ := compB.nonempty_supp
        have hEqA : (G.induce {v : V | v ∉ Finset.univ \ partRight}).connectedComponentMk ⟨a, ha⟩ =
            compA := by simpa [ConnectedComponent.mem_supp_iff] using hMemA
        have hEqB : (G.induce {v : V | v ∉ Finset.univ \ partRight}).connectedComponentMk ⟨b, hb⟩ =
            compB := by simpa [ConnectedComponent.mem_supp_iff] using hMemB
        rw [← hEqA, ← hEqB] at hEq ⊢
        have hReach : (G.induce {v : V | v ∉ cut}).Reachable ⟨a, incR ha⟩ ⟨b, incR hb⟩ :=
          ConnectedComponent.exact hEq
        have haR : a ∈ partRight := by simpa using ha
        obtain ⟨walk⟩ := hReach
        rcases walk_stays_in_part hUnionSymm hNoEdgeSymm walk haR with ⟨_, hReachR⟩
        exact ConnectedComponent.eq.mpr hReachR
  have hGe : compCount G (Finset.univ \ partLeft) + compCount G (Finset.univ \ partRight) ≤
      compCount G cut := by
    rw [compCount_eq_fintype_card, compCount_eq_fintype_card, compCount_eq_fintype_card,
      ← Fintype.card_sum]
    exact Fintype.card_le_of_injective _ hInj
  omega

omit [Fintype V] in
/-- Every walk in `G - cut` either avoids the edge `s(u, v)` or connects both endpoints to `{u, v}`
inside `(G - s(u, v)) - cut`. -/
lemma walk_deleteEdges_dichotomy {G : SimpleGraph V} {u v : V} {cut : Finset V}
    (hu : u ∉ cut) (hv : v ∉ cut)
    {a b : {w : V // w ∉ cut}}
    (walk : (G.induce {w : V | w ∉ cut}).Walk a b) :
    ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable a b ∨
      ((((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable a ⟨u, hu⟩ ∨
        ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable a ⟨v, hv⟩) ∧
       (((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable b ⟨u, hu⟩ ∨
        ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable b ⟨v, hv⟩)) := by
  induction walk with
  | nil =>
      exact Or.inl (Reachable.refl _)
  | @cons x y z hAdj rest ih =>
      by_cases hEq : s(x.1, y.1) = s(u, v)
      · right
        rw [Sym2.eq_iff] at hEq
        have hxUV : x = ⟨u, hu⟩ ∨ x = ⟨v, hv⟩ := by
          rcases hEq with ⟨hxU, _⟩ | ⟨hxV, _⟩
          · exact Or.inl (Subtype.ext hxU)
          · exact Or.inr (Subtype.ext hxV)
        have hyUV : y = ⟨u, hu⟩ ∨ y = ⟨v, hv⟩ := by
          rcases hEq with ⟨_, hyV⟩ | ⟨_, hyU⟩
          · exact Or.inr (Subtype.ext hyV)
          · exact Or.inl (Subtype.ext hyU)
        refine ⟨?_, ?_⟩
        · rcases hxUV with rfl | rfl
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · rcases ih with hYZ | ⟨_, hZ⟩
          · rcases hyUV with rfl | rfl
            · exact Or.inl hYZ.symm
            · exact Or.inr hYZ.symm
          · exact hZ
      · have hAdjDel : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Adj x y :=
          deleteEdges_singleton_adj.mpr ⟨hAdj, hEq⟩
        rcases ih with hYZ | ⟨hY, hZ⟩
        · exact Or.inl (hAdjDel.reachable.trans hYZ)
        · exact Or.inr ⟨hY.imp hAdjDel.reachable.trans hAdjDel.reachable.trans, hZ⟩

/-- Deleting a single edge increases the number of connected components outside any cut by at most
one. -/
lemma compCount_deleteEdges_singleton_le (G : SimpleGraph V) (u v : V) (cut : Finset V) :
    compCount (G.deleteEdges {s(u, v)}) cut ≤ compCount G cut + 1 := by
  classical
  by_cases hBoth : u ∉ cut ∧ v ∉ cut
  · rcases hBoth with ⟨hu, hv⟩
    let hle : (G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut} ≤
        G.induce {w : V | w ∉ cut} := fun _ _ hAdj => hAdj.1
    let mapComp : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent →
        (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
      ConnectedComponent.map (Hom.ofLE hle)
    let compU := ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk ⟨u, hu⟩
    let compV := ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk ⟨v, hv⟩
    have hInjOn : Set.InjOn mapComp {comp | comp ≠ compV} := by
      intro compA hA compB hB hEq
      obtain ⟨a, hMemA⟩ := compA.nonempty_supp
      obtain ⟨b, hMemB⟩ := compB.nonempty_supp
      have hEqA : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk a =
          compA := by simpa [ConnectedComponent.mem_supp_iff] using hMemA
      have hEqB : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk b =
          compB := by simpa [ConnectedComponent.mem_supp_iff] using hMemB
      rw [← hEqA] at hA hEq ⊢
      rw [← hEqB] at hB hEq ⊢
      have hReachG : (G.induce {w : V | w ∉ cut}).Reachable a b :=
        ConnectedComponent.exact (by simpa [mapComp] using hEq)
      obtain ⟨walk⟩ := hReachG
      rcases walk_deleteEdges_dichotomy hu hv walk with hReachH | ⟨hAUV, hBUV⟩
      · exact ConnectedComponent.eq.mpr hReachH
      · have hAU : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk a =
            compU := by
          rcases hAUV with hU | hV
          · exact ConnectedComponent.eq.mpr hU
          · exact absurd (ConnectedComponent.eq.mpr hV) hA
        have hBU : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk b =
            compU := by
          rcases hBUV with hU | hV
          · exact ConnectedComponent.eq.mpr hU
          · exact absurd (ConnectedComponent.eq.mpr hV) hB
        exact hAU.trans hBU.symm
    have hCard : (Finset.univ.erase compV).card ≤
        Fintype.card (G.induce {w : V | w ∉ cut}).ConnectedComponent := by
      calc
        (Finset.univ.erase compV).card
            = ((Finset.univ.erase compV).image mapComp).card := by
              symm
              refine Finset.card_image_of_injOn ?_
              intro compA hA compB hB hEq
              exact hInjOn (Finset.mem_erase.mp hA).1 (Finset.mem_erase.mp hB).1 hEq
        _ ≤ Fintype.card (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
              Finset.card_le_univ _
    rw [compCount_eq_fintype_card, compCount_eq_fintype_card]
    have hErase : (Finset.univ.erase compV).card + 1 =
        Fintype.card ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ compV), Finset.card_univ]
      have hPos :
          0 < Fintype.card ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent :=
        Fintype.card_pos_iff.mpr ⟨compV⟩
      omega
    omega
  · have hEq : compCount (G.deleteEdges {s(u, v)}) cut = compCount G cut := by
      refine compCount_congr_outside fun a b ha hb => ?_
      rw [deleteEdges_singleton_adj]
      refine ⟨fun h => h.1, fun hAdj => ⟨hAdj, ?_⟩⟩
      intro hEqE
      rw [Sym2.eq_iff] at hEqE
      rcases hEqE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hBoth ⟨ha, hb⟩
      · exact hBoth ⟨hb, ha⟩
    omega

/-- If deleting `s(u, v)` strictly increases `compCount` outside `cut`, then both endpoints avoid
`cut` and lie in distinct components of `(G - s(u, v)) - cut`. -/
lemma endpoints_separated_of_compCount_deleteEdges_gt {G : SimpleGraph V} {u v : V}
    {cut : Finset V}
    (hGt : compCount G cut < compCount (G.deleteEdges {s(u, v)}) cut) :
    ∃ (hu : u ∉ cut) (hv : v ∉ cut),
      ¬ ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hBoth : u ∉ cut ∧ v ∉ cut := by
    by_contra hNot
    have hEq : compCount (G.deleteEdges {s(u, v)}) cut = compCount G cut := by
      refine compCount_congr_outside fun a b ha hb => ?_
      rw [deleteEdges_singleton_adj]
      refine ⟨fun h => h.1, fun hAdj => ⟨hAdj, ?_⟩⟩
      intro hEqE
      rw [Sym2.eq_iff] at hEqE
      rcases hEqE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hNot ⟨ha, hb⟩
      · exact hNot ⟨hb, ha⟩
    omega
  rcases hBoth with ⟨hu, hv⟩
  refine ⟨hu, hv, ?_⟩
  intro hReachUV
  let hle : (G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut} ≤ G.induce {w : V | w ∉ cut} :=
    fun _ _ hAdj => hAdj.1
  let mapComp : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent →
      (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE hle)
  have hInj : Function.Injective mapComp := by
    intro compA compB hEq
    obtain ⟨a, hMemA⟩ := compA.nonempty_supp
    obtain ⟨b, hMemB⟩ := compB.nonempty_supp
    have hEqA : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk a =
        compA := by simpa [ConnectedComponent.mem_supp_iff] using hMemA
    have hEqB : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk b =
        compB := by simpa [ConnectedComponent.mem_supp_iff] using hMemB
    rw [← hEqA, ← hEqB] at hEq ⊢
    have hReachG : (G.induce {w : V | w ∉ cut}).Reachable a b :=
      ConnectedComponent.exact (by simpa [mapComp] using hEq)
    obtain ⟨walk⟩ := hReachG
    rcases walk_deleteEdges_dichotomy hu hv walk with hReachH | ⟨hAUV, hBUV⟩
    · exact ConnectedComponent.eq.mpr hReachH
    · have hAU : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable a ⟨u, hu⟩ :=
        hAUV.elim id (fun hAV => hAV.trans hReachUV.symm)
      have hBU : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).Reachable b ⟨u, hu⟩ :=
        hBUV.elim id (fun hBV => hBV.trans hReachUV.symm)
      exact ConnectedComponent.eq.mpr (hAU.trans hBU.symm)
  have hLe : compCount (G.deleteEdges {s(u, v)}) cut ≤ compCount G cut :=
    Nat.card_le_card_of_injective mapComp hInj
  omega

/-- Every edge of a minimally unit-tough graph on at least three vertices admits a
toughness-critical cut. -/
theorem exists_critical_cut [DecidableEq V] {G : SimpleGraph V}
    (hCard : 3 ≤ Fintype.card V) (hMin : IsMinimallyUnitTough G)
    {u v : V} (hAdj : G.Adj u v) :
    ∃ cut : Finset V, IsCriticalCut G u v cut := by
  have hNotTough : ¬ IsUnitTough (G.deleteEdges {s(u, v)}) :=
    hMin.2 (s(u, v)) (G.mem_edgeSet.mpr hAdj)
  unfold IsUnitTough at hNotTough
  push Not at hNotTough
  rcases hNotTough with ⟨cut, hGePair, hGtCard⟩
  have hDelLe : compCount (G.deleteEdges {s(u, v)}) cut ≤ compCount G cut + 1 :=
    compCount_deleteEdges_singleton_le G u v cut
  have hNonempty : cut.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    have hGLe : compCount G ∅ ≤ 1 := by
      by_contra hGGe
      have hTough := hMin.1 ∅ (by omega)
      simp at hTough
      omega
    have hDelGt : compCount G ∅ < compCount (G.deleteEdges {s(u, v)}) ∅ := by omega
    rcases endpoints_separated_of_compCount_deleteEdges_gt hDelGt with ⟨hu, hv, hSep⟩
    let H := G.deleteEdges {s(u, v)}
    let compU := (H.induce {w : V | w ∉ (∅ : Finset V)}).connectedComponentMk ⟨u, hu⟩
    let compV := (H.induce {w : V | w ∉ (∅ : Finset V)}).connectedComponentMk ⟨v, hv⟩
    have hCompNe : compU ≠ compV := fun hEq => hSep (ConnectedComponent.exact hEq)
    let partU := compVerts H ∅ compU
    let restU := Finset.univ \ partU
    have hvRest : v ∈ restU := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvInU => ?_⟩
      rcases mem_compVerts_iff.mp hvInU with ⟨_, hEq⟩
      exact hCompNe hEq.symm
    have huPart : u ∈ partU := mem_compVerts_iff.mpr ⟨hu, rfl⟩
    have hCardSum : partU.card + restU.card = Fintype.card V := by
      have hS : restU.card = Fintype.card V - partU.card := by
        dsimp [restU]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hLe := Finset.card_le_univ partU
      omega
    by_cases hPartGe : 2 ≤ partU.card
    · have hUnion : partU.erase u ∪ restU = Finset.univ \ {u} := by
        ext w
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_singleton, true_and, restU]
        constructor
        · rintro (⟨hwu, _⟩ | hNot)
          · exact hwu
          · intro rfl; exact hNot huPart
        · intro hwu
          by_cases hwP : w ∈ partU
          · exact Or.inl ⟨hwu, hwP⟩
          · exact Or.inr hwP
      have hDisj : Disjoint (partU.erase u) restU := by
        rw [Finset.disjoint_left]
        intro w hwL hwR
        exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_erase.mp hwL).2
      have hNoEdge : ∀ a ∈ partU.erase u, ∀ b ∈ restU, ¬ G.Adj a b := by
        intro a ha b hb hAdjAB
        have hau : a ≠ u := (Finset.mem_erase.mp ha).1
        have haP : a ∈ partU := (Finset.mem_erase.mp ha).2
        have hbNotP : b ∉ partU := (Finset.mem_sdiff.mp hb).2
        have hAdjH : H.Adj a b := by
          rw [deleteEdges_singleton_adj]
          refine ⟨hAdjAB, ?_⟩
          intro hEqE
          rw [Sym2.eq_iff] at hEqE
          rcases hEqE with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hau rfl
          · exact hbNotP huPart
        have hbP : b ∈ partU := by
          rcases mem_compVerts_iff.mp haP with ⟨_, hEqA⟩
          refine mem_compVerts_iff.mpr ⟨by simp, ?_⟩
          rw [← hEqA]
          exact ConnectedComponent.eq.mpr
            (Adj.reachable (G := H.induce {w : V | w ∉ (∅ : Finset V)}) hAdjH.symm)
        exact hbNotP hbP
      have hSplit := compCount_eq_add_of_separated G hUnion hDisj hNoEdge
      have hLeftPos : 0 < compCount G (Finset.univ \ partU.erase u) := by
        refine compCount_pos_of_nonempty_sdiff G ?_
        have hNe : (partU.erase u).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem huPart]
          omega
        rcases hNe with ⟨w, hw⟩
        exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hw]⟩⟩
      have hRightPos : 0 < compCount G (Finset.univ \ restU) := by
        refine compCount_pos_of_nonempty_sdiff G ?_
        exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvRest]⟩⟩
      have hTough := hMin.1 {u} (by omega)
      simp at hTough
      omega
    · have hRestGe : 2 ≤ restU.card := by omega
      have hUnion : partU ∪ restU.erase v = Finset.univ \ {v} := by
        ext w
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_singleton, true_and, restU]
        constructor
        · rintro (hwP | ⟨hwv, _⟩)
          · intro rfl; exact (Finset.mem_sdiff.mp hvRest).2 hwP
          · exact hwv
        · intro hwv
          by_cases hwP : w ∈ partU
          · exact Or.inl hwP
          · exact Or.inr ⟨hwv, hwP⟩
      have hDisj : Disjoint partU (restU.erase v) := by
        rw [Finset.disjoint_left]
        intro w hwL hwR
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hwR).2).2 hwL
      have hNoEdge : ∀ a ∈ partU, ∀ b ∈ restU.erase v, ¬ G.Adj a b := by
        intro a ha b hb hAdjAB
        have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
        have hbNotP : b ∉ partU := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2
        have hAdjH : H.Adj a b := by
          rw [deleteEdges_singleton_adj]
          refine ⟨hAdjAB, ?_⟩
          intro hEqE
          rw [Sym2.eq_iff] at hEqE
          rcases hEqE with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hbv rfl
          · exact (Finset.mem_sdiff.mp hvRest).2 ha
        have hbP : b ∈ partU := by
          rcases mem_compVerts_iff.mp ha with ⟨_, hEqA⟩
          refine mem_compVerts_iff.mpr ⟨by simp, ?_⟩
          rw [← hEqA]
          exact ConnectedComponent.eq.mpr
            (Adj.reachable (G := H.induce {w : V | w ∉ (∅ : Finset V)}) hAdjH.symm)
        exact hbNotP hbP
      have hSplit := compCount_eq_add_of_separated G hUnion hDisj hNoEdge
      have hLeftPos : 0 < compCount G (Finset.univ \ partU) := by
        refine compCount_pos_of_nonempty_sdiff G ?_
        exact ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huPart]⟩⟩
      have hRightPos : 0 < compCount G (Finset.univ \ restU.erase v) := by
        refine compCount_pos_of_nonempty_sdiff G ?_
        have hNe : (restU.erase v).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hvRest]
          omega
        rcases hNe with ⟨w, hw⟩
        exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hw]⟩⟩
      have hTough := hMin.1 {v} (by omega)
      simp at hTough
      omega
  have hCutPos : 1 ≤ cut.card := Finset.card_pos.mpr hNonempty
  have hCompEq : compCount G cut = cut.card := by
    by_cases hPair : 2 ≤ compCount G cut
    · have hLe := hMin.1 cut hPair
      omega
    · omega
  have hDelEq : compCount (G.deleteEdges {s(u, v)}) cut = cut.card + 1 := by omega
  have hDelGt : compCount G cut < compCount (G.deleteEdges {s(u, v)}) cut := by omega
  rcases endpoints_separated_of_compCount_deleteEdges_gt hDelGt with ⟨hu, hv, hSep⟩
  exact ⟨cut, ⟨hNonempty, hu, hv, hCompEq, hDelEq, hSep⟩⟩

/-- Open-neighborhood bound for a toughness-critical cut: the union of open neighborhoods of the
two endpoints avoids at least `cut.card - 1` vertices outside `{u, v}`. -/
theorem card_union_neighbors_le_of_critical_cut [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {cut : Finset V}
    (hCrit : IsCriticalCut G u v cut) :
    ((G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}).card + cut.card + 1 ≤
      Fintype.card V := by
  classical
  let compU := ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk
    ⟨u, hCrit.left_not_mem⟩
  let compV := ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).connectedComponentMk
    ⟨v, hCrit.right_not_mem⟩
  have hCompNe : compU ≠ compV := fun hEq => hCrit.separated (ConnectedComponent.exact hEq)
  have huv : u ≠ v := by
    intro hEq
    subst hEq
    exact hCrit.separated (Reachable.refl _)
  let otherComps : Finset ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent :=
    (Finset.univ.erase compU).erase compV
  let rep : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent → V :=
    fun comp => (compVerts_nonempty comp).choose
  have hRepMem : ∀ comp, rep comp ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp :=
    fun comp => (compVerts_nonempty comp).choose_spec
  let avoid := otherComps.image rep
  have hInj : Set.InjOn rep (otherComps : Set _) := by
    intro compA _ compB _ hEq
    by_contra hNe
    exact Finset.disjoint_left.mp (disjoint_compVerts hNe) (hRepMem compA) (hEq ▸ hRepMem compB)
  have hAvoidCard : avoid.card = cut.card - 1 := by
    rw [Finset.card_image_of_injOn hInj]
    have hVMem : compV ∈ Finset.univ.erase compU :=
      Finset.mem_erase.mpr ⟨hCompNe.symm, Finset.mem_univ compV⟩
    rw [Finset.card_erase_of_mem hVMem, Finset.card_erase_of_mem (Finset.mem_univ compU),
      Finset.card_univ, ← compCount_eq_fintype_card (G.deleteEdges {s(u, v)}) cut,
      hCrit.del_comp_eq]
    omega
  have hDisjPair : Disjoint ((G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}) {u, v} :=
    Finset.sdiff_disjoint
  have hDisjAvoid :
      Disjoint (((G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}) ∪ {u, v}) avoid := by
    rw [Finset.disjoint_left]
    intro w hwU hwA
    rcases Finset.mem_image.mp hwA with ⟨comp, hComp, rfl⟩
    have hCompNeV : comp ≠ compV := (Finset.mem_erase.mp hComp).1
    have hCompNeU : comp ≠ compU := (Finset.mem_erase.mp (Finset.mem_erase.mp hComp).2).1
    have hRepComp := hRepMem comp
    have hRepNeU : rep comp ≠ u := by
      intro hEq
      have huIn : u ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp :=
        (congrArg (· ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp) hEq).mp hRepComp
      rcases mem_compVerts_iff.mp huIn with ⟨_, hCompEq⟩
      exact hCompNeU hCompEq.symm
    have hRepNeV : rep comp ≠ v := by
      intro hEq
      have hvIn : v ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp :=
        (congrArg (· ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp) hEq).mp hRepComp
      rcases mem_compVerts_iff.mp hvIn with ⟨_, hCompEq⟩
      exact hCompNeV hCompEq.symm
    rcases Finset.mem_union.mp hwU with hwOpen | hwPair
    · have hwNbr := (Finset.mem_sdiff.mp hwOpen).1
      rcases Finset.mem_union.mp hwNbr with hAdjU | hAdjV
      · have hAdjG : G.Adj u (rep comp) := (G.mem_neighborFinset u _).mp hAdjU
        have hAdjH : (G.deleteEdges {s(u, v)}).Adj u (rep comp) := by
          rw [deleteEdges_singleton_adj]
          refine ⟨hAdjG, ?_⟩
          intro hEqE
          rw [Sym2.eq_iff] at hEqE
          rcases hEqE with ⟨_, hR⟩ | ⟨hUV, _⟩
          · exact hRepNeV hR
          · exact huv hUV
        have huIn : u ∈ compVerts (G.deleteEdges {s(u, v)}) cut compU :=
          mem_compVerts_iff.mpr ⟨hCrit.left_not_mem, rfl⟩
        exact hCompNeU (comp_eq_of_adj_mem_compVerts hRepComp huIn hAdjH.symm)
      · have hAdjG : G.Adj v (rep comp) := (G.mem_neighborFinset v _).mp hAdjV
        have hAdjH : (G.deleteEdges {s(u, v)}).Adj v (rep comp) := by
          rw [deleteEdges_singleton_adj]
          refine ⟨hAdjG, ?_⟩
          intro hEqE
          rw [Sym2.eq_iff] at hEqE
          rcases hEqE with ⟨hVU, _⟩ | ⟨_, hR⟩
          · exact huv hVU.symm
          · exact hRepNeU hR
        have hvIn : v ∈ compVerts (G.deleteEdges {s(u, v)}) cut compV :=
          mem_compVerts_iff.mpr ⟨hCrit.right_not_mem, rfl⟩
        exact hCompNeV (comp_eq_of_adj_mem_compVerts hRepComp hvIn hAdjH.symm)
    · rcases Finset.mem_insert.mp hwPair with hEqU | hEqV
      · exact hRepNeU hEqU
      · exact hRepNeV (Finset.mem_singleton.mp hEqV)
  have hPairCard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hTotal :
      ((((G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}) ∪ {u, v}) ∪ avoid).card ≤
        Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hDisjAvoid, Finset.card_union_of_disjoint hDisjPair,
    hPairCard, hAvoidCard] at hTotal
  have hCutPos : 1 ≤ cut.card := Finset.card_pos.mpr hCrit.nonempty
  omega

end ComponentTools

end KriesellMinimallyTough
