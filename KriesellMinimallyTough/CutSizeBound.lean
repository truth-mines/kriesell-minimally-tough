module

public import KriesellMinimallyTough.Defs
public import Mathlib.Tactic.Linarith

/-!
# Universal Lower Bound on Critical Cut Cardinality

This module proves that whenever a minimally unit-tough finite simple graph `G` has minimum degree
exceeding `n / 4 + 5` (stated integrally as `Fintype.card V + 20 < 4 * degBound`), every
toughness-critical cut `cut` of every edge satisfies `degBound ≤ cut.card + 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace KriesellMinimallyTough

open SimpleGraph

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex deletion leaving at least one component has a smallest component whose size times
the component count is at most the number of remaining vertices. -/
lemma exists_min_compVerts (G : SimpleGraph V) (cut : Finset V)
    (hPos : 0 < compCount G cut) :
    ∃ compMin : (G.induce {v : V | v ∉ cut}).ConnectedComponent,
      compCount G cut * (compVerts G cut compMin).card + cut.card ≤ Fintype.card V := by
  classical
  have hNonempty : (Finset.univ :
      Finset (G.induce {v : V | v ∉ cut}).ConnectedComponent).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, ← compCount_eq_fintype_card]
    exact hPos
  obtain ⟨compMin, _, hMin⟩ :=
    Finset.exists_min_image Finset.univ (fun comp => (compVerts G cut comp).card) hNonempty
  refine ⟨compMin, ?_⟩
  have hSum := sum_card_compVerts G cut
  have hBound :
      compCount G cut * (compVerts G cut compMin).card ≤
        ∑ comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent, (compVerts G cut comp).card := by
    calc
      compCount G cut * (compVerts G cut compMin).card
          = ∑ _comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent,
              (compVerts G cut compMin).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, compCount_eq_fintype_card]
      _ ≤ ∑ comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent,
            (compVerts G cut comp).card :=
          Finset.sum_le_sum fun comp _ => hMin comp (Finset.mem_univ comp)
  have hCutLe : cut.card ≤ Fintype.card V := Finset.card_le_univ cut
  omega

omit [Fintype V] in
/-- A finset of cardinality at least two that does not contain both `u` and `v` contains a vertex
distinct from both `u` and `v`. -/
lemma exists_mem_ne_pair {s : Finset V} {u v : V}
    (hCard : 2 ≤ s.card) (hNotBoth : ¬ (u ∈ s ∧ v ∈ s)) :
    ∃ x ∈ s, x ≠ u ∧ x ≠ v := by
  by_cases hu : u ∈ s
  · have hv : v ∉ s := fun hv => hNotBoth ⟨hu, hv⟩
    have hErase : (s.erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hu]
      omega
    rcases hErase with ⟨x, hx⟩
    exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1,
      fun hEq => hv (hEq ▸ (Finset.mem_erase.mp hx).2)⟩
  · by_cases hv : v ∈ s
    · have hErase : (s.erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
        omega
      rcases hErase with ⟨x, hx⟩
      exact ⟨x, (Finset.mem_erase.mp hx).2,
        fun hEq => hu (hEq ▸ (Finset.mem_erase.mp hx).2), (Finset.mem_erase.mp hx).1⟩
    · have hNe : s.Nonempty := Finset.card_pos.mp (by omega)
      rcases hNe with ⟨x, hx⟩
      exact ⟨x, hx, fun hEq => hu (hEq ▸ hx), fun hEq => hv (hEq ▸ hx)⟩

/-- Any vertex inside a component `comp` of `(G - s(u, v)) - cut` has degree in `G` at most its
degree inside `comp` plus `cut.card + 1`. -/
lemma degree_le_inter_comp_add_cut_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {cut : Finset V}
    {comp : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent}
    {x : V} (hx : x ∈ compVerts (G.deleteEdges {s(u, v)}) cut comp) :
    G.degree x ≤
      (G.neighborFinset x ∩ compVerts (G.deleteEdges {s(u, v)}) cut comp).card + cut.card + 1 := by
  let extra : Finset V := if x = u then {v} else if x = v then {u} else ∅
  have hSub :
      G.neighborFinset x ⊆
        (G.neighborFinset x ∩ compVerts (G.deleteEdges {s(u, v)}) cut comp) ∪ cut ∪ extra := by
    intro w hw
    have hAdj : G.Adj x w := (G.mem_neighborFinset x w).mp hw
    by_cases hwCut : w ∈ cut
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwCut)
    · by_cases hEq : s(x, w) = s(u, v)
      · refine Finset.mem_union_right _ ?_
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨hxU, hwV⟩ | ⟨hxV, hwU⟩
        · simp [extra, hxU, hwV]
        · by_cases hvu : v = u
          · simp [extra, hxV, hwU, hvu]
          · simp [extra, hxV, hwU, hvu]
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, ?_⟩))
        have hAdjDel : (G.deleteEdges {s(u, v)}).Adj x w :=
          deleteEdges_singleton_adj.mpr ⟨hAdj, hEq⟩
        rcases mem_compVerts_iff.mp hx with ⟨_, hCompEq⟩
        refine mem_compVerts_iff.mpr ⟨hwCut, ?_⟩
        rw [← hCompEq]
        exact ConnectedComponent.eq.mpr
          (Adj.reachable (G := (G.deleteEdges {s(u, v)}).induce {y : V | y ∉ cut}) hAdjDel.symm)
  have hExtra : extra.card ≤ 1 := by
    dsimp [extra]
    split_ifs <;> simp
  calc
    G.degree x = (G.neighborFinset x).card := (G.card_neighborFinset_eq_degree x).symm
    _ ≤ ((G.neighborFinset x ∩ compVerts (G.deleteEdges {s(u, v)}) cut comp) ∪ cut ∪ extra).card :=
        Finset.card_le_card hSub
    _ ≤ ((G.neighborFinset x ∩ compVerts (G.deleteEdges {s(u, v)}) cut comp) ∪ cut).card +
          extra.card := Finset.card_union_le _ _
    _ ≤ (G.neighborFinset x ∩ compVerts (G.deleteEdges {s(u, v)}) cut comp).card +
          cut.card + extra.card := by
        have hU := Finset.card_union_le
          (G.neighborFinset x ∩ compVerts (G.deleteEdges {s(u, v)}) cut comp) cut
        omega
    _ ≤ (G.neighborFinset x ∩ compVerts (G.deleteEdges {s(u, v)}) cut comp).card +
          cut.card + 1 := by omega

end Helpers

section MainBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Elimination of the small-cut regime (`cut.card ≤ 2`) in the critical cut lower bound. -/
lemma absurd_small_critical_cut {G : SimpleGraph V} [DecidableRel G.Adj]
    {degBound : ℕ} {u v : V} {cut : Finset V}
    (hMin : IsMinimallyUnitTough G)
    (hDeg : ∀ w : V, degBound ≤ G.degree w)
    (hLargeDeg : Fintype.card V + 20 < 4 * degBound)
    (hCardGe : 9 ≤ Fintype.card V)
    (hDegGe : 8 ≤ degBound)
    (hCrit : IsCriticalCut G u v cut)
    (hCutLe : cut.card ≤ 2)
    (compMin : ((G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}).ConnectedComponent)
    (hMinBound : (cut.card + 1) * (compVerts (G.deleteEdges {s(u, v)}) cut compMin).card +
      cut.card ≤ Fintype.card V)
    (hCompGe : 2 ≤ (compVerts (G.deleteEdges {s(u, v)}) cut compMin).card) :
    False := by
  let compSet := compVerts (G.deleteEdges {s(u, v)}) cut compMin
  have hNotBothUV : ¬ (u ∈ compSet ∧ v ∈ compSet) := by
    rintro ⟨hu, hv⟩
    rcases mem_compVerts_iff.mp hu with ⟨_, hEqU⟩
    rcases mem_compVerts_iff.mp hv with ⟨_, hEqV⟩
    exact hCrit.separated (ConnectedComponent.exact (hEqU.trans hEqV.symm))
  have hCompCardGe : 4 ≤ compSet.card := by
    by_contra hLt
    rcases exists_mem_ne_pair hCompGe hNotBothUV with ⟨z, hz, hzu, hzv⟩
    have hDegZ := hDeg z
    have hUb := degree_le_del_compVerts_add_cut_of_ne hz hzu hzv
    change G.degree z ≤ compSet.card - 1 + cut.card at hUb
    omega
  -- Pick an internal edge inside `compSet`.
  have hCompNe : compSet.Nonempty := Finset.card_pos.mp (by omega)
  rcases hCompNe with ⟨x, hx⟩
  have hDegXIn : 1 ≤ (G.neighborFinset x ∩ compSet).card := by
    have hDegX := hDeg x
    have hUb := degree_le_inter_comp_add_cut_succ hx
    change G.degree x ≤ (G.neighborFinset x ∩ compSet).card + cut.card + 1 at hUb
    omega
  rcases Finset.card_pos.mp hDegXIn with ⟨y, hyMem⟩
  have hAdjXY : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hyMem).1
  have hy : y ∈ compSet := (Finset.mem_inter.mp hyMem).2
  -- Obtain a critical cut `cutAlt` for the internal edge `s(x, y)`.
  obtain ⟨cutAlt, hCritAlt⟩ := exists_critical_cut (by omega) hMin hAdjXY
  let restSet : Finset V := (Finset.univ \ compSet) \ cut
  let cutIn : Finset V := cutAlt ∩ compSet
  let cutRest : Finset V := cutAlt ∩ restSet
  let cutShared : Finset V := cutAlt ∩ cut
  have hDisjCompCut : Disjoint compSet cut := by
    rw [Finset.disjoint_left]
    intro w hwC hwCut
    exact not_mem_cut_of_mem_compVerts hwC hwCut
  have hDisjCompRest : Disjoint compSet restSet := by
    rw [Finset.disjoint_left]
    intro w hwC hwR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwR).1).2 hwC
  have hDisjCutRest : Disjoint cut restSet := by
    rw [Finset.disjoint_left]
    intro w hwCut hwR
    exact (Finset.mem_sdiff.mp hwR).2 hwCut
  have hCutAltDecomp : cutAlt = cutIn ∪ cutRest ∪ cutShared := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      cutIn, cutRest, cutShared, restSet]
    tauto
  have hCutAltCard : cutAlt.card = cutIn.card + cutRest.card + cutShared.card := by
    have hDisjInRest : Disjoint cutIn cutRest :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjCompRest
    have hDisjUnionShared : Disjoint (cutIn ∪ cutRest) cutShared := by
      rw [Finset.disjoint_union_left]
      exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjCompCut,
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjCutRest.symm⟩
    conv_lhs => rw [hCutAltDecomp]
    rw [Finset.card_union_of_disjoint hDisjUnionShared, Finset.card_union_of_disjoint hDisjInRest]
  have hSharedLe : cutShared.card ≤ cut.card := Finset.card_le_card Finset.inter_subset_right
  -- Component counts inside `compSet` and `restSet`.
  let inCut : Finset V := (Finset.univ \ compSet) ∪ cutIn
  let restCut : Finset V := (Finset.univ \ restSet) ∪ cutRest
  let innerCount : ℕ := compCount (G.deleteEdges {s(x, y)}) inCut
  let restCount : ℕ := compCount G restCut
  -- `x` and `y` lie in distinct components of `(G - s(x, y)) - inCut`, so `2 ≤ innerCount`.
  have hxNotIn : x ∉ inCut := by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
      not_or, not_not, inCut, cutIn]
    exact ⟨hx, fun h => hCritAlt.left_not_mem h.1⟩
  have hyNotIn : y ∉ inCut := by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
      not_or, not_not, inCut, cutIn]
    exact ⟨hy, fun h => hCritAlt.right_not_mem h.1⟩
  have hInSubAlt : {w : V | w ∉ inCut} ⊆ {w : V | w ∉ cutAlt} := by
    intro w hw hwAlt
    apply hw
    by_cases hwC : w ∈ compSet
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwAlt, hwC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩)
  have hSepIn :
      ¬ ((G.deleteEdges {s(x, y)}).induce {w : V | w ∉ inCut}).Reachable
          ⟨x, hxNotIn⟩ ⟨y, hyNotIn⟩ := by
    intro hReach
    exact hCritAlt.separated
      (hReach.map
        (⟨fun w => ⟨w.1, hInSubAlt w.2⟩, fun h => h⟩ :
          (G.deleteEdges {s(x, y)}).induce {w : V | w ∉ inCut} →g
            (G.deleteEdges {s(x, y)}).induce {w : V | w ∉ cutAlt}))
  have hInnerGePair : 2 ≤ innerCount := by
    classical
    let compX := ((G.deleteEdges {s(x, y)}).induce {w : V | w ∉ inCut}).connectedComponentMk
      ⟨x, hxNotIn⟩
    let compY := ((G.deleteEdges {s(x, y)}).induce {w : V | w ∉ inCut}).connectedComponentMk
      ⟨y, hyNotIn⟩
    have hNe : compX ≠ compY := fun hEq => hSepIn (ConnectedComponent.exact hEq)
    have hPair : ({compX, compY} : Finset _).card ≤
        Fintype.card ((G.deleteEdges {s(x, y)}).induce {w : V | w ∉ inCut}).ConnectedComponent :=
      Finset.card_le_univ _
    rw [Finset.card_pair hNe, ← compCount_eq_fintype_card] at hPair
    exact hPair
  -- Upper bound `restCount ≤ cutRest.card + cut.card` using unit-toughness on `blocker`.
  let blocker : Finset V :=
    if u ∈ compSet then cutRest ∪ cut ∪ {u}
    else if v ∈ compSet then cutRest ∪ cut ∪ {v}
    else cutRest ∪ cut
  have hBlockerCard : blocker.card ≤ cutRest.card + cut.card + 1 := by
    dsimp [blocker]
    split_ifs
    · calc
        (cutRest ∪ cut ∪ {u}).card ≤ (cutRest ∪ cut).card + ({u} : Finset V).card :=
          Finset.card_union_le _ _
        _ ≤ cutRest.card + cut.card + 1 := by
          have hU := Finset.card_union_le cutRest cut
          simp at hU ⊢
          omega
    · calc
        (cutRest ∪ cut ∪ {v}).card ≤ (cutRest ∪ cut).card + ({v} : Finset V).card :=
          Finset.card_union_le _ _
        _ ≤ cutRest.card + cut.card + 1 := by
          have hU := Finset.card_union_le cutRest cut
          simp at hU ⊢
          omega
    · calc
        (cutRest ∪ cut).card ≤ cutRest.card + cut.card := Finset.card_union_le _ _
        _ ≤ cutRest.card + cut.card + 1 := by omega
  have hRestBound : restCount ≤ cutRest.card + cut.card := by
    by_cases hRestEmpty : restCount = 0
    · omega
    · let survIn : Finset V := compSet \ blocker
      let survRest : Finset V := restSet \ cutRest
      have hRestDisjBlockerExtra : ∀ w ∈ restSet, w ∈ blocker ↔ w ∈ cutRest := by
        intro w hwR
        have hwNotComp : w ∉ compSet := Finset.disjoint_right.mp hDisjCompRest hwR
        have hwNotCut : w ∉ cut := Finset.disjoint_right.mp hDisjCutRest hwR
        dsimp [blocker]
        split_ifs with huIn hvIn
        · simp only [Finset.mem_union, Finset.mem_singleton, hwNotCut, or_false]
          constructor
          · rintro (hCR | rfl)
            · exact hCR
            · exact absurd huIn hwNotComp
          · exact Or.inl
        · simp only [Finset.mem_union, Finset.mem_singleton, hwNotCut, or_false]
          constructor
          · rintro (hCR | rfl)
            · exact hCR
            · exact absurd hvIn hwNotComp
          · exact Or.inl
        · simp [hwNotCut]
      have hUnionSurv : survIn ∪ survRest = Finset.univ \ blocker := by
        ext w
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, survIn, survRest]
        constructor
        · rintro (⟨_, hwNotB⟩ | ⟨hwR, hwNotCR⟩)
          · exact hwNotB
          · rwa [hRestDisjBlockerExtra w hwR]
        · intro hwNotB
          by_cases hwC : w ∈ compSet
          · exact Or.inl ⟨hwC, hwNotB⟩
          · have hwNotCut : w ∉ cut := by
              intro hwCut
              apply hwNotB
              dsimp [blocker]
              split_ifs <;> simp [hwCut]
            have hwR : w ∈ restSet :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩, hwNotCut⟩
            exact Or.inr ⟨hwR, fun hCR => hwNotB ((hRestDisjBlockerExtra w hwR).mpr hCR)⟩
      have hDisjSurv : Disjoint survIn survRest :=
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hDisjCompRest
      have hNoEdgeSurv : ∀ a ∈ survIn, ∀ b ∈ survRest, ¬ G.Adj a b := by
        intro a ha b hb hAdjAB
        have haC : a ∈ compSet := (Finset.mem_sdiff.mp ha).1
        have haNotB : a ∉ blocker := (Finset.mem_sdiff.mp ha).2
        have hbR : b ∈ restSet := (Finset.mem_sdiff.mp hb).1
        have hbNotC : b ∉ compSet := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbR).1).2
        have hbNotCut : b ∉ cut := (Finset.mem_sdiff.mp hbR).2
        have haNeU : a ≠ u := by
          intro rfl
          apply haNotB
          dsimp [blocker]
          simp [haC]
        have haNeV : a ≠ v := by
          intro rfl
          apply haNotB
          dsimp [blocker]
          by_cases huIn : u ∈ compSet
          · exact absurd ⟨huIn, haC⟩ hNotBothUV
          · simp [huIn, haC]
        have hAdjDel : (G.deleteEdges {s(u, v)}).Adj a b := by
          rw [deleteEdges_singleton_adj]
          refine ⟨hAdjAB, ?_⟩
          intro hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact haNeU rfl
          · exact haNeV rfl
        rcases mem_compVerts_iff.mp haC with ⟨_, hCompEq⟩
        have hbInC : b ∈ compSet := by
          refine mem_compVerts_iff.mpr ⟨hbNotCut, ?_⟩
          rw [← hCompEq]
          exact ConnectedComponent.eq.mpr
            (Adj.reachable (G := (G.deleteEdges {s(u, v)}).induce {w : V | w ∉ cut}) hAdjDel.symm)
        exact hbNotC hbInC
      have hSplit := compCount_eq_add_of_separated G hUnionSurv hDisjSurv hNoEdgeSurv
      have hSurvInNe : survIn.Nonempty := by
        have hInterCard : (compSet ∩ blocker).card ≤ 1 := by
          have hSub : compSet ∩ blocker ⊆
              if u ∈ compSet then {u} else if v ∈ compSet then {v} else ∅ := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwC, hwB⟩
            have hwNotCut : w ∉ cut := Finset.disjoint_left.mp hDisjCompCut hwC
            have hwNotCR : w ∉ cutRest := fun h =>
              Finset.disjoint_left.mp hDisjCompRest hwC (Finset.mem_inter.mp h).2
            dsimp [blocker] at hwB
            split_ifs at hwB ⊢ <;> simp_all
          calc
            (compSet ∩ blocker).card
                ≤ (if u ∈ compSet then ({u} : Finset V)
                    else if v ∈ compSet then {v} else ∅).card := Finset.card_le_card hSub
            _ ≤ 1 := by split_ifs <;> simp
        rw [← Finset.card_pos]
        have hSdiff : survIn.card = compSet.card - (blocker ∩ compSet).card := Finset.card_sdiff
        rw [Finset.inter_comm] at hSdiff
        omega
      have hLeftPos : 0 < compCount G (Finset.univ \ survIn) := by
        refine compCount_pos_of_nonempty_sdiff G ?_
        rcases hSurvInNe with ⟨w, hw⟩
        exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hw]⟩⟩
      have hRestCutEq : Finset.univ \ survRest = restCut := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          survRest, restCut]
        tauto
      rw [hRestCutEq] at hSplit
      have hTough := hMin.1 blocker (by omega)
      change compCount G blocker ≤ blocker.card at hTough
      omega
  -- Compare `cutAlt.card + 1` with `innerCount + restCount + (cut.card - cutShared.card)`.
  have hRestoreBound := compCount_le_add_sdiff (G.deleteEdges {s(x, y)})
    (show cutAlt ⊆ cutAlt ∪ cut from Finset.subset_union_left)
  have hDiffCut : ((cutAlt ∪ cut) \ cutAlt).card = cut.card - cutShared.card := by
    have hEq : (cutAlt ∪ cut) \ cutAlt = cut \ cutShared := by
      ext w
      simp [cutShared]
      tauto
    rw [hEq, Finset.card_sdiff]
    have hInter : cutShared ∩ cut = cutShared :=
      Finset.inter_eq_left.mpr Finset.inter_subset_right
    rw [hInter]
  have hSubIn : cutAlt ∪ cut ⊆ inCut := by
    intro w hw
    by_cases hwC : w ∈ compSet
    · rcases Finset.mem_union.mp hw with hwAlt | hwCut
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwAlt, hwC⟩)
      · exact absurd hwCut (Finset.disjoint_left.mp hDisjCompCut hwC)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩)
  have hSubRest : cutAlt ∪ cut ⊆ restCut := by
    intro w hw
    by_cases hwR : w ∈ restSet
    · rcases Finset.mem_union.mp hw with hwAlt | hwCut
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwAlt, hwR⟩)
      · exact absurd hwCut (Finset.disjoint_right.mp hDisjCutRest hwR)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwR⟩)
  have hCoverInRest : inCut ∩ restCut ⊆ cutAlt ∪ cut := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwIn, hwRest⟩
    by_contra hwNot
    have hwNotAlt : w ∉ cutAlt := fun h => hwNot (Finset.mem_union_left _ h)
    have hwNotCut : w ∉ cut := fun h => hwNot (Finset.mem_union_right _ h)
    by_cases hwC : w ∈ compSet
    · rcases Finset.mem_union.mp hwIn with hOut | hCR
      · exact (Finset.mem_sdiff.mp hOut).2 hwC
      · exact hwNotAlt (Finset.mem_inter.mp hCR).1
    · have hwR : w ∈ restSet :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩, hwNotCut⟩
      rcases Finset.mem_union.mp hwRest with hOut | hCR
      · exact (Finset.mem_sdiff.mp hOut).2 hwR
      · exact hwNotAlt (Finset.mem_inter.mp hCR).1
  have hSplitAlt := compCount_le_add_of_inter_subset (G.deleteEdges {s(x, y)})
    hSubIn hSubRest hCoverInRest
  have hAgreeRest : compCount (G.deleteEdges {s(x, y)}) restCut = restCount := by
    refine compCount_congr_outside fun a b ha hb => ?_
    rw [deleteEdges_singleton_adj]
    refine ⟨fun h => h.1, fun hAdj => ⟨hAdj, ?_⟩⟩
    intro hEq
    have haR : a ∈ restSet := by
      by_contra haNotR
      exact ha (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haNotR⟩))
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hDisjCompRest hx haR
    · exact Finset.disjoint_left.mp hDisjCompRest hy haR
  rw [hCritAlt.del_comp_eq, hDiffCut] at hRestoreBound
  rw [hAgreeRest] at hSplitAlt
  have hInnerLb : cutIn.card + 1 ≤ innerCount + 2 * cut.card := by
    change cutAlt.card + 1 ≤ compCount (G.deleteEdges {s(x, y)}) (cutAlt ∪ cut) +
      (cut.card - cutShared.card) at hRestoreBound
    change compCount (G.deleteEdges {s(x, y)}) (cutAlt ∪ cut) ≤ innerCount + restCount at hSplitAlt
    omega
  -- Choose a smallest component of `(G - s(x, y)) - inCut` to upper-bound internal degree.
  obtain ⟨dMin, hDMinBound⟩ := exists_min_compVerts (G.deleteEdges {s(x, y)}) inCut (by omega)
  let dSet := compVerts (G.deleteEdges {s(x, y)}) inCut dMin
  have hInCutCard : inCut.card = Fintype.card V - compSet.card + cutIn.card := by
    have hDisjIn : Disjoint (Finset.univ \ compSet) cutIn := by
      rw [Finset.disjoint_left]
      intro w hwS hwCI
      exact (Finset.mem_sdiff.mp hwS).2 (Finset.mem_inter.mp hwCI).2
    rw [Finset.card_union_of_disjoint hDisjIn, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ]
  have hCompLeUniv : compSet.card ≤ Fintype.card V := Finset.card_le_univ compSet
  have hCutInLeComp : cutIn.card ≤ compSet.card := Finset.card_le_card Finset.inter_subset_right
  have hDMinPack : innerCount * dSet.card + cutIn.card ≤ compSet.card := by
    change innerCount * dSet.card + inCut.card ≤ Fintype.card V at hDMinBound
    omega
  have hDSetPos : 1 ≤ dSet.card := card_compVerts_pos dMin
  have hDSetSubComp : dSet ⊆ compSet := by
    intro w hw
    have hwNotIn := not_mem_cut_of_mem_compVerts hw
    by_contra hwNotC
    exact hwNotIn (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNotC⟩))
  have hInnerDegBound :
      ∃ w ∈ compSet, 2 * (G.neighborFinset w ∩ compSet).card ≤ compSet.card + 2 * cut.card + 1 := by
    by_cases hUnitD : dSet.card = 1
    · rcases Finset.card_pos.mp (by omega : 0 < dSet.card) with ⟨w, hw⟩
      refine ⟨w, hDSetSubComp hw, ?_⟩
      -- Every neighbor of `w` in `compSet` lies in `cutIn` or via `s(x, y)`.
      let extraXY : Finset V := if w = x then {y} else if w = y then {x} else ∅
      have hSubNbr : G.neighborFinset w ∩ compSet ⊆ cutIn ∪ extraXY := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzN, hzC⟩
        have hAdjWZ : G.Adj w z := (G.mem_neighborFinset w z).mp hzN
        by_cases hzCI : z ∈ cutIn
        · exact Finset.mem_union_left _ hzCI
        · by_cases hEqE : s(w, z) = s(x, y)
          · refine Finset.mem_union_right _ ?_
            rw [Sym2.eq_iff] at hEqE
            rcases hEqE with ⟨hwX, hzY⟩ | ⟨hwY, hzX⟩
            · simp [extraXY, hwX, hzY]
            · by_cases hyx : y = x
              · simp [extraXY, hwY, hzX, hyx]
              · simp [extraXY, hwY, hzX, hyx]
          · exfalso
            have hzNotIn : z ∉ inCut := by
              simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or,
                not_not, inCut]
              exact ⟨hzC, hzCI⟩
            have hAdjDel : (G.deleteEdges {s(x, y)}).Adj w z :=
              deleteEdges_singleton_adj.mpr ⟨hAdjWZ, hEqE⟩
            rcases mem_compVerts_iff.mp hw with ⟨_, hEqW⟩
            have hzInD : z ∈ dSet := by
              refine mem_compVerts_iff.mpr ⟨hzNotIn, ?_⟩
              rw [← hEqW]
              exact ConnectedComponent.eq.mpr
                (Adj.reachable (G := (G.deleteEdges {s(x, y)}).induce {t : V | t ∉ inCut})
                  hAdjDel.symm)
            have hwz : w ≠ z := hAdjWZ.ne
            have hPair : ({w, z} : Finset V).card ≤ dSet.card :=
              Finset.card_le_card (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
            rw [Finset.card_pair hwz] at hPair
            omega
      have hExtraCard : extraXY.card ≤ 1 := by
        dsimp [extraXY]
        split_ifs <;> simp
      have hNbrLe : (G.neighborFinset w ∩ compSet).card ≤ cutIn.card + 1 := by
        calc
          (G.neighborFinset w ∩ compSet).card ≤ (cutIn ∪ extraXY).card := Finset.card_le_card hSubNbr
          _ ≤ cutIn.card + extraXY.card := Finset.card_union_le _ _
          _ ≤ cutIn.card + 1 := by omega
      have hPackUnit : innerCount + cutIn.card ≤ compSet.card := by
        rw [hUnitD, mul_one] at hDMinPack
        exact hDMinPack
      omega
    · have hDSetGePair : 2 ≤ dSet.card := by omega
      have hNotBothXY : ¬ (x ∈ dSet ∧ y ∈ dSet) := by
        rintro ⟨hxD, hyD⟩
        rcases mem_compVerts_iff.mp hxD with ⟨_, hEqX⟩
        rcases mem_compVerts_iff.mp hyD with ⟨_, hEqY⟩
        exact hSepIn (ConnectedComponent.exact (hEqX.trans hEqY.symm))
      rcases exists_mem_ne_pair hDSetGePair hNotBothXY with ⟨w, hw, hwx, hwy⟩
      refine ⟨w, hDSetSubComp hw, ?_⟩
      have hSubNbr : G.neighborFinset w ∩ compSet ⊆ dSet.erase w ∪ cutIn := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzN, hzC⟩
        have hAdjWZ : G.Adj w z := (G.mem_neighborFinset w z).mp hzN
        by_cases hzCI : z ∈ cutIn
        · exact Finset.mem_union_right _ hzCI
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hAdjWZ.ne.symm, ?_⟩)
          have hzNotIn : z ∉ inCut := by
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or,
              not_not, inCut]
            exact ⟨hzC, hzCI⟩
          have hAdjDel : (G.deleteEdges {s(x, y)}).Adj w z := by
            rw [deleteEdges_singleton_adj]
            refine ⟨hAdjWZ, ?_⟩
            intro hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hwx rfl
            · exact hwy rfl
          rcases mem_compVerts_iff.mp hw with ⟨_, hEqW⟩
          refine mem_compVerts_iff.mpr ⟨hzNotIn, ?_⟩
          rw [← hEqW]
          exact ConnectedComponent.eq.mpr
            (Adj.reachable (G := (G.deleteEdges {s(x, y)}).induce {t : V | t ∉ inCut})
              hAdjDel.symm)
      have hNbrLe : (G.neighborFinset w ∩ compSet).card ≤ dSet.card - 1 + cutIn.card := by
        calc
          (G.neighborFinset w ∩ compSet).card ≤ (dSet.erase w ∪ cutIn).card :=
            Finset.card_le_card hSubNbr
          _ ≤ (dSet.erase w).card + cutIn.card := Finset.card_union_le _ _
          _ = dSet.card - 1 + cutIn.card := by rw [Finset.card_erase_of_mem hw]
      have hCutPos : 1 ≤ cut.card := Finset.card_pos.mpr hCrit.nonempty
      have hAlg : 2 * (dSet.card - 1 + cutIn.card) ≤ compSet.card + 2 * cut.card + 1 := by
        have hPackZ : (innerCount : ℤ) * (dSet.card : ℤ) + (cutIn.card : ℤ) ≤
            (compSet.card : ℤ) := by exact_mod_cast hDMinPack
        have hTGePair : (2 : ℤ) ≤ (innerCount : ℤ) := by omega
        have hTGeR : (cutIn.card : ℤ) + 1 - 2 * (cut.card : ℤ) ≤ (innerCount : ℤ) := by omega
        have hSGe : (2 : ℤ) ≤ (dSet.card : ℤ) := by omega
        have hKPos : (1 : ℤ) ≤ (cut.card : ℤ) := by omega
        have hGoalZ : 2 * ((dSet.card : ℤ) - 1 + (cutIn.card : ℤ)) ≤
            (compSet.card : ℤ) + 2 * (cut.card : ℤ) + 1 := by
          by_cases hSmallR : (cutIn.card : ℤ) ≤ 2 * (cut.card : ℤ) + 1
          · nlinarith only [hPackZ, hTGePair, hSGe, hSmallR]
          · set excess : ℤ := (cutIn.card : ℤ) + 1 - 2 * (cut.card : ℤ)
            have hExcessGe : 3 ≤ excess := by omega
            have hPackExcess :
                excess * (dSet.card : ℤ) + (cutIn.card : ℤ) ≤ (compSet.card : ℤ) := by
              nlinarith only [hPackZ, hTGeR, hSGe]
            have hTripleExcess :
                3 * excess ≤ (compSet.card : ℤ) - (2 * (cut.card : ℤ) - 1) := by
              nlinarith only [hPackExcess, hSGe, hExcessGe]
            nlinarith only [hPackExcess, hTripleExcess, hExcessGe, hKPos]
        omega
      omega
  rcases hInnerDegBound with ⟨w, hwC, hWIn⟩
  have hDegW := hDeg w
  have hDegUb := degree_le_inter_comp_add_cut_succ hwC
  change G.degree w ≤ (G.neighborFinset w ∩ compSet).card + cut.card + 1 at hDegUb
  have hCutPos : 1 ≤ cut.card := Finset.card_pos.mpr hCrit.nonempty
  have hPairDeg : 2 * degBound ≤ compSet.card + 4 * cut.card + 3 := by omega
  change (cut.card + 1) * compSet.card + cut.card ≤ Fintype.card V at hMinBound
  have hCutSplit : cut.card = 1 ∨ cut.card = 2 := by omega
  rcases hCutSplit with hK | hK
  · rw [hK] at hMinBound hPairDeg
    omega
  · rw [hK] at hMinBound hPairDeg
    omega

/-- **Critical Cut Lower Bound:** In any minimally unit-tough finite simple graph whose minimum
degree exceeds `n / 4 + 5`, every toughness-critical cut `cut` of every edge satisfies
`degBound ≤ cut.card + 2`. -/
theorem critical_cut_ge_deg_sub_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {degBound : ℕ} {u v : V} {cut : Finset V}
    (hMin : IsMinimallyUnitTough G)
    (hDeg : ∀ w : V, degBound ≤ G.degree w)
    (hLargeDeg : Fintype.card V + 20 < 4 * degBound)
    (_hAdj : G.Adj u v)
    (hCrit : IsCriticalCut G u v cut) :
    degBound ≤ cut.card + 2 := by
  have hDegLtCard : degBound < Fintype.card V :=
    lt_of_le_of_lt (hDeg u) (G.degree_lt_card_verts u)
  have hDegGe : 8 ≤ degBound := by omega
  have hCardGe : 9 ≤ Fintype.card V := by omega
  have hDelPos : 0 < compCount (G.deleteEdges {s(u, v)}) cut := by
    rw [hCrit.del_comp_eq]
    omega
  obtain ⟨compMin, hMinBound⟩ := exists_min_compVerts (G.deleteEdges {s(u, v)}) cut hDelPos
  rw [hCrit.del_comp_eq] at hMinBound
  let compSet := compVerts (G.deleteEdges {s(u, v)}) cut compMin
  have hCompPos : 1 ≤ compSet.card := card_compVerts_pos compMin
  by_cases hUnitComp : compSet.card = 1
  · rcases Finset.card_pos.mp (by omega : 0 < compSet.card) with ⟨x, hx⟩
    have hDegX := hDeg x
    have hUb := degree_le_del_compVerts_add_cut_succ hx
    change G.degree x ≤ compSet.card - 1 + cut.card + 1 at hUb
    omega
  · have hCompGe : 2 ≤ compSet.card := by omega
    by_cases hCutGe : 3 ≤ cut.card
    · by_contra hLt
      have hCutUb : cut.card + 3 ≤ degBound := by omega
      have hNotBothUV : ¬ (u ∈ compSet ∧ v ∈ compSet) := by
        rintro ⟨hu, hv⟩
        rcases mem_compVerts_iff.mp hu with ⟨_, hEqU⟩
        rcases mem_compVerts_iff.mp hv with ⟨_, hEqV⟩
        exact hCrit.separated (ConnectedComponent.exact (hEqU.trans hEqV.symm))
      rcases exists_mem_ne_pair hCompGe hNotBothUV with ⟨x, hx, hxu, hxv⟩
      have hDegX := hDeg x
      have hUb := degree_le_del_compVerts_add_cut_of_ne hx hxu hxv
      change G.degree x ≤ compSet.card - 1 + cut.card at hUb
      have hDegZ : (degBound : ℤ) ≤ (compSet.card : ℤ) - 1 + (cut.card : ℤ) := by omega
      have hPackZ : ((cut.card : ℤ) + 1) * (compSet.card : ℤ) + (cut.card : ℤ) ≤
          (Fintype.card V : ℤ) := by exact_mod_cast hMinBound
      have hCutGeZ : (3 : ℤ) ≤ (cut.card : ℤ) := by omega
      have hCutUbZ : (cut.card : ℤ) + 3 ≤ (degBound : ℤ) := by omega
      have hLargeZ : (Fintype.card V : ℤ) + 20 < 4 * (degBound : ℤ) := by omega
      have hProdNonneg : 0 ≤ ((cut.card : ℤ) - 3) * ((degBound : ℤ) - 3 - (cut.card : ℤ)) :=
        mul_nonneg (by omega) (by omega)
      nlinarith only [hDegZ, hPackZ, hCutGeZ, hCutUbZ, hLargeZ, hProdNonneg]
    · exact False.elim (absurd_small_critical_cut hMin hDeg hLargeDeg hCardGe hDegGe hCrit
        (by omega) compMin hMinBound hCompGe)

end MainBound

end KriesellMinimallyTough
