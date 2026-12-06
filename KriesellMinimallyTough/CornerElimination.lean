module

public import KriesellMinimallyTough.EdgeCounting
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Elimination of the Low-Beta and High-Beta Corner Regions

This module rules out the two remaining cut-density intervals for minimally unit-tough graphs on
at least 300 vertices assuming `100 * degBound ≥ 33 * n + 600`:

- the low-beta regime `beta ∈ (33/100, 43/125)` via the giant almost-clique component `K` and
  outer-component degree counting;
- the high-beta regime `beta ∈ (123/250, 1/2)` via deficit counting into isolated components and
  neighborhood packing across a secondary critical cut.
-/

set_option autoImplicit false

@[expose] public section

namespace KriesellMinimallyTough

open SimpleGraph

section CornerHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every component in `comps` intersects `target`, then `comps.card ≤ target.card`. -/
lemma card_comps_le_card_of_hit {H : SimpleGraph V} {cut : Finset V}
    (comps : Finset (H.induce {w : V | w ∉ cut}).ConnectedComponent)
    (target : Finset V)
    (hHit : ∀ comp ∈ comps, (compVerts H cut comp ∩ target).Nonempty) :
    comps.card ≤ target.card := by
  classical
  let pick : (H.induce {w : V | w ∉ cut}).ConnectedComponent → V :=
    fun comp =>
      if h : (compVerts H cut comp ∩ target).Nonempty then h.choose
      else (compVerts_nonempty comp).choose
  have hPickMem : ∀ comp ∈ comps, pick comp ∈ compVerts H cut comp ∩ target := by
    intro comp hComp
    dsimp [pick]
    rw [dite_eq_left (hHit comp hComp)]
    exact (hHit comp hComp).choose_spec
  have hInj : Set.InjOn pick (comps : Set _) := by
    intro compA hA compB hB hEq
    by_contra hNe
    have hMemA : pick compA ∈ compVerts H cut compA := (Finset.mem_inter.mp (hPickMem compA hA)).1
    have hMemB : pick compB ∈ compVerts H cut compB := (Finset.mem_inter.mp (hPickMem compB hB)).1
    exact Finset.disjoint_left.mp (disjoint_compVerts hNe) hMemA (hEq ▸ hMemB)
  have hSub : comps.image pick ⊆ target := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨comp, hComp, rfl⟩
    exact (Finset.mem_inter.mp (hPickMem comp hComp)).2
  calc
    comps.card = (comps.image pick).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ target.card := Finset.card_le_card hSub

omit [Fintype V] in
/-- For any critical cut `cutAlt` of `s(uAlt, vAlt)`, every common neighbor of `uAlt` and `vAlt`
lies in `cutAlt`. -/
lemma common_neighbor_mem_critical_cut {G : SimpleGraph V} [DecidableRel G.Adj]
    {uAlt vAlt w : V} {cutAlt : Finset V}
    (hCrit : IsCriticalCut G uAlt vAlt cutAlt)
    (hAdjU : G.Adj uAlt w) (hAdjV : G.Adj vAlt w) :
    w ∈ cutAlt := by
  by_contra hwNot
  have hwu : w ≠ uAlt := hAdjU.ne.symm
  have hwv : w ≠ vAlt := hAdjV.ne.symm
  have hDelU : ((G.deleteEdges {s(uAlt, vAlt)}).induce {t : V | t ∉ cutAlt}).Adj
      ⟨uAlt, hCrit.left_not_mem⟩ ⟨w, hwNot⟩ := by
    change (G.deleteEdges {s(uAlt, vAlt)}).Adj uAlt w
    rw [deleteEdges_singleton_adj]
    refine ⟨hAdjU, ?_⟩
    intro hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, hW⟩ | ⟨_, hW⟩
    · exact hwv hW
    · exact hwu hW
  have hDelV : ((G.deleteEdges {s(uAlt, vAlt)}).induce {t : V | t ∉ cutAlt}).Adj
      ⟨w, hwNot⟩ ⟨vAlt, hCrit.right_not_mem⟩ := by
    change (G.deleteEdges {s(uAlt, vAlt)}).Adj w vAlt
    rw [deleteEdges_singleton_adj]
    refine ⟨hAdjV.symm, ?_⟩
    intro hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨hW, _⟩ | ⟨hW, _⟩
    · exact hwu hW
    · exact hwv hW
  exact hCrit.separated (hDelU.reachable.trans hDelV.reachable)

end CornerHelpers

section LowBetaCorner

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Low-Beta Corner Elimination:** For `n ≥ 300` and `degBound ≥ (33/100) * n + 6`, no critical
cut can have normalized size `beta < 43/125`. -/
theorem absurd_low_beta_corner {G : SimpleGraph V} [DecidableRel G.Adj]
    {degBound : ℕ} {u v : V} {cut : Finset V}
    (hMin : IsMinimallyUnitTough G)
    (hDeg : ∀ w : V, degBound ≤ G.degree w)
    (hCardLarge : 300 ≤ Fintype.card V)
    (hDegBound : 33 * Fintype.card V + 600 ≤ 100 * degBound)
    (hCrit : IsCriticalCut G u v cut)
    (hBounds : CutCountingBounds G cut (33 / 100 : ℚ))
    (hBetaHi : (cut.card : ℚ) / (Fintype.card V : ℚ) < (43 / 125 : ℚ)) :
    False := by
  classical
  set nQ : ℚ := (Fintype.card V : ℚ)
  set beta : ℚ := (cut.card : ℚ) / nQ
  set tau : ℚ := 1 - 2 * beta
  have hNGe : (300 : ℚ) ≤ nQ := by
    dsimp [nQ]
    exact_mod_cast hCardLarge
  have hNPos : (0 : ℚ) < nQ := by linarith only [hNGe]
  have hCutEqBeta : (cut.card : ℚ) = beta * nQ := by
    dsimp [beta]
    field_simp [ne_of_gt hNPos]
  have hBetaLo : (33 / 100 : ℚ) < beta := hBounds.beta_gt_slope
  have hTauLo : (39 / 125 : ℚ) < tau := by dsimp [tau]; linarith only [hBetaHi]
  have hTauHi : tau < (17 / 50 : ℚ) := by dsimp [tau]; linarith only [hBetaLo]
  have hDegRat : (33 / 100 : ℚ) * nQ + 6 ≤ (degBound : ℚ) := by
    have hQ : 33 * nQ + 600 ≤ 100 * (degBound : ℚ) := by
      dsimp [nQ]
      exact_mod_cast hDegBound
    linarith only [hQ]
  let outSet : Finset V := Finset.univ \ cut
  have hBetaLeSplit : beta ≤ splitBeta (33 / 100 : ℚ) := by
    unfold splitBeta
    linarith only [hBetaHi]
  have hCrossUp : (crossEdgeCount G outSet cut : ℚ) ≤
      upperLeftPoly (33 / 100 : ℚ) beta * nQ ^ 2 :=
    hBounds.cross_le_upper_left hBetaLeSplit
  have hGapLe : upperLeftPoly (33 / 100 : ℚ) beta - lowerPoly (33 / 100 : ℚ) beta ≤
      (67 / 10000 : ℚ) := by
    unfold upperLeftPoly lowerPoly
    have hProd : (0 : ℚ) ≤ (beta - 33 / 100) * (17 / 20 - beta) :=
      mul_nonneg (by linarith only [hBetaLo]) (by linarith only [hBetaHi])
    nlinarith only [hProd]
  -- Pick the largest connected component `cliqueCand` of `G - cut`.
  have hCompsNe : (Finset.univ :
      Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, ← compCount_eq_fintype_card,
      hCrit.comp_eq]
    exact Finset.card_pos.mpr hCrit.nonempty
  obtain ⟨compMax, _, hCompMax⟩ :=
    Finset.exists_max_image Finset.univ (fun comp => (compVerts G cut comp).card) hCompsNe
  let cliqueCand : Finset V := compVerts G cut compMax
  let otherComps : Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
    Finset.univ.erase compMax
  let outRest : Finset V := outSet \ cliqueCand
  let tMax : ℕ := cliqueCand.card - 1
  let tRest : ℕ := ∑ comp ∈ otherComps, ((compVerts G cut comp).card - 1)
  have hCliqueSubOut : cliqueCand ⊆ outSet := compVerts_subset_sdiff compMax
  have hCliquePos : 1 ≤ cliqueCand.card := card_compVerts_pos compMax
  have hOutRestBiUnion : otherComps.biUnion (compVerts G cut) = outRest := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff,
      otherComps, outRest, outSet, cliqueCand, mem_compVerts_iff]
    constructor
    · rintro ⟨comp, hNe, hwCut, hEq⟩
      refine ⟨⟨trivial, hwCut⟩, ?_⟩
      rintro ⟨_, hEqMax⟩
      exact hNe (hEq.symm.trans hEqMax)
    · rintro ⟨⟨_, hwCut⟩, hNotMax⟩
      refine ⟨(G.induce {x : V | x ∉ cut}).connectedComponentMk ⟨w, hwCut⟩, ?_, hwCut, rfl⟩
      intro hEq
      exact hNotMax ⟨hwCut, hEq⟩
  have hExcessTotal : tMax + tRest + 2 * cut.card = Fintype.card V := by
    have hE := sum_compVerts_excess G cut
    rw [hCrit.comp_eq] at hE
    have hSplit :
        ∑ comp : (G.induce {w : V | w ∉ cut}).ConnectedComponent,
            ((compVerts G cut comp).card - 1) =
          tMax + tRest := by
      dsimp [tMax, tRest, otherComps, cliqueCand]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ compMax)]
    omega
  have hHalfNat : 2 * cut.card + 1 ≤ Fintype.card V := card_le_of_critical_cut hCrit
  have hTauSumQ : (tMax : ℚ) + (tRest : ℚ) = tau * nQ := by
    have hQ : (tMax : ℚ) + (tRest : ℚ) + 2 * (cut.card : ℚ) = nQ := by
      dsimp [nQ]
      exact_mod_cast hExcessTotal
    dsimp [tau]
    linarith only [hQ, hCutEqBeta]
  -- Decompose `crossEdgeCount G outSet outSet`.
  have hSelfSplit :
      crossEdgeCount G outSet outSet =
        crossEdgeCount G cliqueCand cliqueCand + crossEdgeCount G outRest outRest := by
    have hEqOut : (Finset.univ :
        Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent).biUnion (compVerts G cut) =
        outSet := biUnion_compVerts G cut
    rw [← hEqOut, crossEdgeCount_biUnion_compVerts G cut, ← hOutRestBiUnion,
      crossEdgeCount_biUnion_compVerts G cut]
    dsimp [otherComps, cliqueCand]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ compMax)]
  have hCliqueSelf : crossEdgeCount G cliqueCand cliqueCand + missingEdgeCount G cliqueCand =
      tMax ^ 2 + tMax := by
    have hEq := crossEdgeCount_self_add_missing G cliqueCand
    have hId : cliqueCand.card * (cliqueCand.card - 1) = tMax ^ 2 + tMax := by
      dsimp [tMax]
      have hC : cliqueCand.card = (cliqueCand.card - 1) + 1 := by omega
      conv_lhs => rw [hC]
      rw [add_mul, one_mul, sq, Nat.add_sub_cancel]
    omega
  have hRestSelfUb : crossEdgeCount G outRest outRest ≤ tRest ^ 2 + tRest := by
    rw [← hOutRestBiUnion, crossEdgeCount_biUnion_compVerts G cut]
    let ex : (G.induce {w : V | w ∉ cut}).ConnectedComponent → ℕ :=
      fun comp => (compVerts G cut comp).card - 1
    have hTerm : ∀ comp,
        crossEdgeCount G (compVerts G cut comp) (compVerts G cut comp) ≤
          (ex comp) ^ 2 + ex comp := by
      intro comp
      have hLe := crossEdgeCount_self_le G (compVerts G cut comp)
      have hPos := card_compVerts_pos comp
      have hId : (compVerts G cut comp).card * ((compVerts G cut comp).card - 1) =
          (ex comp) ^ 2 + ex comp := by
        dsimp [ex]
        have hSub : (compVerts G cut comp).card = ((compVerts G cut comp).card - 1) + 1 := by omega
        conv_lhs => rw [hSub]
        rw [add_mul, one_mul, sq, Nat.add_sub_cancel]
      omega
    calc
      ∑ comp ∈ otherComps, crossEdgeCount G (compVerts G cut comp) (compVerts G cut comp)
          ≤ ∑ comp ∈ otherComps, ((ex comp) ^ 2 + ex comp) :=
            Finset.sum_le_sum fun comp _ => hTerm comp
      _ = (∑ comp ∈ otherComps, (ex comp) ^ 2) + ∑ comp ∈ otherComps, ex comp :=
            Finset.sum_add_distrib
      _ ≤ (∑ comp ∈ otherComps, ex comp) ^ 2 + ∑ comp ∈ otherComps, ex comp := by
            have hSq := sum_sq_le_sq_sum otherComps ex
            omega
      _ = tRest ^ 2 + tRest := rfl
  have hSelfUbMul : crossEdgeCount G outSet outSet ≤ tMax * (tMax + tRest) + (tMax + tRest) := by
    have hEqOut : (Finset.univ :
        Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent).biUnion (compVerts G cut) =
        outSet := biUnion_compVerts G cut
    rw [← hEqOut, crossEdgeCount_biUnion_compVerts G cut]
    let ex : (G.induce {w : V | w ∉ cut}).ConnectedComponent → ℕ :=
      fun comp => (compVerts G cut comp).card - 1
    have hTerm : ∀ comp,
        crossEdgeCount G (compVerts G cut comp) (compVerts G cut comp) ≤
          tMax * ex comp + ex comp := by
      intro comp
      have hLe := crossEdgeCount_self_le G (compVerts G cut comp)
      have hPos := card_compVerts_pos comp
      have hMaxC : ex comp ≤ tMax := by
        have hM := hCompMax comp (Finset.mem_univ comp)
        dsimp [ex, tMax, cliqueCand]
        omega
      have hId : (compVerts G cut comp).card * ((compVerts G cut comp).card - 1) =
          ex comp * ex comp + ex comp := by
        dsimp [ex]
        have hSub : (compVerts G cut comp).card = ((compVerts G cut comp).card - 1) + 1 := by omega
        conv_lhs => rw [hSub]
        rw [add_mul, one_mul, Nat.add_sub_cancel]
      have hMul : ex comp * ex comp ≤ tMax * ex comp := Nat.mul_le_mul_right _ hMaxC
      omega
    have hSumEx : ∑ comp : (G.induce {w : V | w ∉ cut}).ConnectedComponent, ex comp =
        tMax + tRest := by
      dsimp [ex, tMax, tRest, otherComps, cliqueCand]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ compMax)]
    calc
      ∑ comp, crossEdgeCount G (compVerts G cut comp) (compVerts G cut comp)
          ≤ ∑ comp, (tMax * ex comp + ex comp) := Finset.sum_le_sum fun comp _ => hTerm comp
      _ = (∑ comp, tMax * ex comp) + ∑ comp, ex comp := Finset.sum_add_distrib
      _ = tMax * (∑ comp, ex comp) + ∑ comp, ex comp := by rw [← Finset.mul_sum]
      _ = tMax * (tMax + tRest) + (tMax + tRest) := by rw [hSumEx]
  -- Lower bound on `crossEdgeCount G outSet outSet`.
  have hOutCard : outSet.card + cut.card = Fintype.card V := by
    dsimp [outSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hCutLe := Finset.card_le_univ cut
    omega
  have hOutCardQ : (outSet.card : ℚ) = (1 - beta) * nQ := by
    have hQ : (outSet.card : ℚ) + (cut.card : ℚ) = nQ := by
      dsimp [nQ]
      exact_mod_cast hOutCard
    linarith only [hQ, hCutEqBeta]
  have hSelfLb :
      (tau ^ 2 - 67 / 10000) * nQ ^ 2 + tau * nQ ≤ (crossEdgeCount G outSet outSet : ℚ) := by
    have hSumDeg :
        ∑ a ∈ outSet, G.degree a = crossEdgeCount G outSet outSet + crossEdgeCount G outSet cut := by
      refine sum_degree_eq_crossEdgeCount_add G Finset.sdiff_disjoint ?_
      intro a _ w _
      by_cases hwCut : w ∈ cut
      · exact Finset.mem_union_right _ hwCut
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwCut⟩)
    have hSumDegGe : outSet.card * degBound ≤ ∑ a ∈ outSet, G.degree a := by
      calc
        outSet.card * degBound = ∑ _a ∈ outSet, degBound := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ outSet, G.degree a := Finset.sum_le_sum fun a _ => hDeg a
    have hQ : (outSet.card : ℚ) * (degBound : ℚ) ≤
        (crossEdgeCount G outSet outSet : ℚ) + (crossEdgeCount G outSet cut : ℚ) := by
      exact_mod_cast (by omega : outSet.card * degBound ≤
        crossEdgeCount G outSet outSet + crossEdgeCount G outSet cut)
    rw [hOutCardQ] at hQ
    have hRemPos : (0 : ℚ) ≤ (1 - beta) * nQ := by nlinarith only [hBetaHi, hNPos]
    have hDegMul : (1 - beta) * nQ * ((33 / 100 : ℚ) * nQ + 6) ≤
        (1 - beta) * nQ * (degBound : ℚ) := mul_le_mul_of_nonneg_left hDegRat hRemPos
    have hUpMinusLow :
        upperLeftPoly (33 / 100 : ℚ) beta * nQ ^ 2 ≤
          ((1 - beta) * (33 / 100 : ℚ) - tau ^ 2 + 67 / 10000) * nQ ^ 2 := by
      have hSqPos : (0 : ℚ) ≤ nQ ^ 2 := by positivity
      have hDiff : upperLeftPoly (33 / 100 : ℚ) beta ≤
          (1 - beta) * (33 / 100 : ℚ) - tau ^ 2 + 67 / 10000 := by
        unfold lowerPoly at hGapLe
        dsimp [tau]
        linarith only [hGapLe]
      nlinarith only [hDiff, hSqPos]
    have hLin : tau * nQ ≤ 6 * (1 - beta) * nQ := by
      dsimp [tau]
      nlinarith only [hBetaHi, hNPos]
    nlinarith only [hQ, hDegMul, hCrossUp, hUpMinusLow, hLin]
  -- Deduce `missingEdgeCount G cliqueCand + 2 * tMax * tRest ≤ (67/10000) * nQ^2`,
  -- `tMax > (289/1000) * nQ`, and `tRest < (116/10000) * nQ`.
  have hMissAndProd :
      (missingEdgeCount G cliqueCand : ℚ) + 2 * (tMax : ℚ) * (tRest : ℚ) ≤
        (67 / 10000 : ℚ) * nQ ^ 2 := by
    have hUbNat :
        crossEdgeCount G outSet outSet + missingEdgeCount G cliqueCand ≤
          tMax ^ 2 + tRest ^ 2 + (tMax + tRest) := by omega
    have hUbQ :
        (crossEdgeCount G outSet outSet : ℚ) + (missingEdgeCount G cliqueCand : ℚ) ≤
          (tMax : ℚ) ^ 2 + (tRest : ℚ) ^ 2 + ((tMax : ℚ) + (tRest : ℚ)) := by exact_mod_cast hUbNat
    have hSqId : ((tMax : ℚ) + (tRest : ℚ)) ^ 2 =
        (tMax : ℚ) ^ 2 + 2 * (tMax : ℚ) * (tRest : ℚ) + (tRest : ℚ) ^ 2 := by ring
    rw [hTauSumQ] at hSqId hUbQ
    nlinarith only [hSelfLb, hUbQ, hSqId]
  have hTMaxGtHalfTau : (tau / 2) * nQ < (tMax : ℚ) := by
    have hUbQ : (crossEdgeCount G outSet outSet : ℚ) ≤
        (tMax : ℚ) * ((tMax : ℚ) + (tRest : ℚ)) + ((tMax : ℚ) + (tRest : ℚ)) := by
      exact_mod_cast hSelfUbMul
    rw [hTauSumQ] at hUbQ
    have hTauSq : (67 / 10000 : ℚ) < tau ^ 2 / 2 := by nlinarith only [hTauLo]
    have hSqPos : (0 : ℚ) < nQ ^ 2 := by positivity
    nlinarith only [hSelfLb, hUbQ, hTauSq, hSqPos, hTauLo, hNPos]
  have hTMaxGt : (289 / 1000 : ℚ) * nQ < (tMax : ℚ) := by
    by_contra hLe
    push Not at hLe
    have hTRestEq : (tRest : ℚ) = tau * nQ - (tMax : ℚ) := by linarith only [hTauSumQ]
    have hMissNonneg : (0 : ℚ) ≤ (missingEdgeCount G cliqueCand : ℚ) := Nat.cast_nonneg _
    have hProdLb :
        2 * ((289 / 1000 : ℚ) * nQ) * (tau * nQ - (289 / 1000 : ℚ) * nQ) ≤
          2 * (tMax : ℚ) * (tRest : ℚ) := by
      have hFactor : (0 : ℚ) ≤ ((289 / 1000 : ℚ) * nQ - (tMax : ℚ)) *
          ((tMax : ℚ) + (289 / 1000 : ℚ) * nQ - tau * nQ) :=
        mul_nonneg (by linarith only [hLe]) (by nlinarith only [hTMaxGtHalfTau, hTauHi, hNPos])
      nlinarith only [hFactor, hTRestEq]
    have hNum : (67 / 10000 : ℚ) * nQ ^ 2 <
        2 * ((289 / 1000 : ℚ) * nQ) * (tau * nQ - (289 / 1000 : ℚ) * nQ) := by
      have hSqPos : (0 : ℚ) < nQ ^ 2 := by positivity
      nlinarith only [hTauLo, hSqPos]
    linarith only [hMissAndProd, hMissNonneg, hProdLb, hNum]
  have hTRestLt : (tRest : ℚ) < (116 / 10000 : ℚ) * nQ := by
    have hMissNonneg : (0 : ℚ) ≤ (missingEdgeCount G cliqueCand : ℚ) := Nat.cast_nonneg _
    have hTRestNonneg : (0 : ℚ) ≤ (tRest : ℚ) := Nat.cast_nonneg _
    nlinarith only [hMissAndProd, hMissNonneg, hTRestNonneg, hTMaxGt, hNPos]
  have hMissUb : (missingEdgeCount G cliqueCand : ℚ) ≤ (67 / 10000 : ℚ) * nQ ^ 2 := by
    have hProdNonneg : (0 : ℚ) ≤ 2 * (tMax : ℚ) * (tRest : ℚ) := by positivity
    linarith only [hMissAndProd, hProdNonneg]
  -- Pick a dense edge `uAlt vAlt` inside `cliqueCand`.
  let missDeg : V → ℕ := fun w => cliqueCand.card - 1 - (G.neighborFinset w ∩ cliqueCand).card
  have hCliqueNe : cliqueCand.Nonempty := compVerts_nonempty compMax
  obtain ⟨uAlt, huAltK, huAltMin⟩ := Finset.exists_min_image cliqueCand missDeg hCliqueNe
  have hMissU : (missDeg uAlt : ℚ) < (232 / 10000 : ℚ) * nQ := by
    have hSumNat : cliqueCand.card * missDeg uAlt ≤ missingEdgeCount G cliqueCand := by
      calc
        cliqueCand.card * missDeg uAlt = ∑ _w ∈ cliqueCand, missDeg uAlt := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ cliqueCand, missDeg w := Finset.sum_le_sum fun w hw => huAltMin w hw
        _ = missingEdgeCount G cliqueCand := rfl
    have hSumQ : (cliqueCand.card : ℚ) * (missDeg uAlt : ℚ) ≤
        (missingEdgeCount G cliqueCand : ℚ) := by exact_mod_cast hSumNat
    have hKCardGt : (289 / 1000 : ℚ) * nQ < (cliqueCand.card : ℚ) := by
      have hC : (tMax : ℚ) + 1 = (cliqueCand.card : ℚ) := by
        dsimp [tMax]
        exact_mod_cast (by omega : cliqueCand.card - 1 + 1 = cliqueCand.card)
      linarith only [hTMaxGt, hC]
    have hMissNonneg : (0 : ℚ) ≤ (missDeg uAlt : ℚ) := Nat.cast_nonneg _
    nlinarith only [hSumQ, hMissUb, hKCardGt, hMissNonneg, hNPos]
  let nbrU : Finset V := G.neighborFinset uAlt ∩ cliqueCand
  have hNbrUCard : nbrU.card + missDeg uAlt = tMax := by
    have hLe := card_inter_self_le_pred G huAltK
    dsimp [nbrU, missDeg, tMax]
    omega
  have hNbrUGt : (2658 / 10000 : ℚ) * nQ < (nbrU.card : ℚ) := by
    have hQ : (nbrU.card : ℚ) + (missDeg uAlt : ℚ) = (tMax : ℚ) := by exact_mod_cast hNbrUCard
    linarith only [hQ, hTMaxGt, hMissU]
  have hNbrUNe : nbrU.Nonempty := by
    rw [← Finset.card_pos]
    have hPos : (0 : ℚ) < (nbrU.card : ℚ) := by linarith only [hNbrUGt, hNPos]
    exact_mod_cast hPos
  obtain ⟨vAlt, hvAltNbr, hvAltMin⟩ := Finset.exists_min_image nbrU missDeg hNbrUNe
  have hvAltK : vAlt ∈ cliqueCand := (Finset.mem_inter.mp hvAltNbr).2
  have hAdjUVAlt : G.Adj uAlt vAlt :=
    (G.mem_neighborFinset uAlt vAlt).mp (Finset.mem_inter.mp hvAltNbr).1
  have hMissV : (missDeg vAlt : ℚ) < (2521 / 100000 : ℚ) * nQ := by
    have hSumNat : nbrU.card * missDeg vAlt ≤ missingEdgeCount G cliqueCand := by
      calc
        nbrU.card * missDeg vAlt = ∑ _w ∈ nbrU, missDeg vAlt := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ nbrU, missDeg w := Finset.sum_le_sum fun w hw => hvAltMin w hw
        _ ≤ ∑ w ∈ cliqueCand, missDeg w :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ => Nat.zero_le _)
        _ = missingEdgeCount G cliqueCand := rfl
    have hSumQ : (nbrU.card : ℚ) * (missDeg vAlt : ℚ) ≤
        (missingEdgeCount G cliqueCand : ℚ) := by exact_mod_cast hSumNat
    have hMissNonneg : (0 : ℚ) ≤ (missDeg vAlt : ℚ) := Nat.cast_nonneg _
    nlinarith only [hSumQ, hMissUb, hNbrUGt, hMissNonneg, hNPos]
  -- Critical cut `cutAlt` for the dense edge `s(uAlt, vAlt)`.
  obtain ⟨cutAlt, hCritAlt⟩ := exists_critical_cut (by omega) hMin hAdjUVAlt
  have hKSdiffUb : (cliqueCand \ cutAlt).card ≤ 2 + missDeg uAlt + missDeg vAlt := by
    let nonNbrU : Finset V := cliqueCand.erase uAlt \ (G.neighborFinset uAlt ∩ cliqueCand)
    let nonNbrV : Finset V := cliqueCand.erase vAlt \ (G.neighborFinset vAlt ∩ cliqueCand)
    have hSub : cliqueCand \ cutAlt ⊆ ({uAlt, vAlt} : Finset V) ∪ nonNbrU ∪ nonNbrV := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwK, hwNotAlt⟩
      by_cases hwu : w = uAlt
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hwu]))
      · by_cases hwv : w = vAlt
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hwv]))
        · by_cases hAdjUW : G.Adj uAlt w
          · by_cases hAdjVW : G.Adj vAlt w
            · exact absurd (common_neighbor_mem_critical_cut hCritAlt hAdjUW hAdjVW) hwNotAlt
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hwv, hwK⟩, fun hM =>
                  hAdjVW ((G.mem_neighborFinset vAlt w).mp (Finset.mem_inter.mp hM).1)⟩)
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hwu, hwK⟩, fun hM =>
                hAdjUW ((G.mem_neighborFinset uAlt w).mp (Finset.mem_inter.mp hM).1)⟩))
    have hCardNonU : nonNbrU.card = missDeg uAlt := by
      have hSubU : G.neighborFinset uAlt ∩ cliqueCand ⊆ cliqueCand.erase uAlt := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwN, hwK⟩
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset uAlt w).mp hwN).ne.symm, hwK⟩
      dsimp [nonNbrU, missDeg]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubU, Finset.card_erase_of_mem huAltK]
    have hCardNonV : nonNbrV.card = missDeg vAlt := by
      have hSubV : G.neighborFinset vAlt ∩ cliqueCand ⊆ cliqueCand.erase vAlt := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwN, hwK⟩
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset vAlt w).mp hwN).ne.symm, hwK⟩
      dsimp [nonNbrV, missDeg]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubV, Finset.card_erase_of_mem hvAltK]
    calc
      (cliqueCand \ cutAlt).card ≤ (({uAlt, vAlt} : Finset V) ∪ nonNbrU ∪ nonNbrV).card :=
        Finset.card_le_card hSub
      _ ≤ (({uAlt, vAlt} : Finset V) ∪ nonNbrU).card + nonNbrV.card := Finset.card_union_le _ _
      _ ≤ ({uAlt, vAlt} : Finset V).card + nonNbrU.card + nonNbrV.card := by
        have hU := Finset.card_union_le ({uAlt, vAlt} : Finset V) nonNbrU
        omega
      _ ≤ 2 + missDeg uAlt + missDeg vAlt := by
        have hP : ({uAlt, vAlt} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
  have hKSdiffQ : ((cliqueCand \ cutAlt).card : ℚ) < (4841 / 100000 : ℚ) * nQ + 2 := by
    have hQ : ((cliqueCand \ cutAlt).card : ℚ) ≤ 2 + (missDeg uAlt : ℚ) + (missDeg vAlt : ℚ) := by
      exact_mod_cast hKSdiffUb
    linarith only [hQ, hMissU, hMissV]
  have hCutInKCard : (cutAlt ∩ cliqueCand).card + (cliqueCand \ cutAlt).card = cliqueCand.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hCutInKGt : (24059 / 100000 : ℚ) * nQ - 1 < ((cutAlt ∩ cliqueCand).card : ℚ) := by
    have hQ : ((cutAlt ∩ cliqueCand).card : ℚ) + ((cliqueCand \ cutAlt).card : ℚ) =
        (tMax : ℚ) + 1 := by
      have hNat : (cutAlt ∩ cliqueCand).card + (cliqueCand \ cutAlt).card = tMax + 1 := by
        dsimp [tMax]
        omega
      exact_mod_cast hNat
    linarith only [hQ, hTMaxGt, hKSdiffQ]
  have hCutOutKLt : ((cutAlt \ cliqueCand).card : ℚ) < (25941 / 100000 : ℚ) * nQ + 1 / 2 := by
    have hHalfAlt : 2 * cutAlt.card + 1 ≤ Fintype.card V := card_le_of_critical_cut hCritAlt
    have hSplitAlt : (cutAlt ∩ cliqueCand).card + (cutAlt \ cliqueCand).card = cutAlt.card :=
      Finset.card_inter_add_card_sdiff cutAlt cliqueCand
    have hQ : 2 * (((cutAlt ∩ cliqueCand).card : ℚ) + ((cutAlt \ cliqueCand).card : ℚ)) + 1 ≤ nQ := by
      dsimp [nQ]
      exact_mod_cast (by omega :
        2 * ((cutAlt ∩ cliqueCand).card + (cutAlt \ cliqueCand).card) + 1 ≤ Fintype.card V)
    linarith only [hQ, hCutInKGt]
  -- Upper bound `crossEdgeCount G cliqueCand cut` and `heavyCut.card`.
  have hOutRestCardGe : cut.card - 1 ≤ outRest.card := by
    have hSdiff : outRest.card + cliqueCand.card = outSet.card := by
      dsimp [outRest]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCliqueSubOut]
      have hLe := Finset.card_le_card hCliqueSubOut
      omega
    dsimp [tMax] at hExcessTotal
    omega
  have hCrossKCutLt : (crossEdgeCount G cliqueCand cut : ℚ) < (537 / 100000 : ℚ) * nQ ^ 2 := by
    have hDisjKR : Disjoint cliqueCand outRest := by
      dsimp [outRest]
      exact Finset.disjoint_sdiff
    have hUnionKR : cliqueCand ∪ outRest = outSet :=
      Finset.union_sdiff_of_subset hCliqueSubOut
    have hCrossSplit :
        crossEdgeCount G cliqueCand cut + crossEdgeCount G outRest cut =
          crossEdgeCount G outSet cut := by
      rw [← crossEdgeCount_union_left G hDisjKR, hUnionKR]
    have hSumDegRest :
        ∑ a ∈ outRest, G.degree a =
          crossEdgeCount G outRest outRest + crossEdgeCount G outRest cut := by
      refine sum_degree_eq_crossEdgeCount_add G
        (Disjoint.mono Finset.sdiff_subset le_rfl Finset.sdiff_disjoint) ?_
      intro a ha w hw
      by_cases hwCut : w ∈ cut
      · exact Finset.mem_union_right _ hwCut
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwCut⟩, fun hwK => ?_⟩)
        have haNotK : a ∉ cliqueCand := (Finset.mem_sdiff.mp ha).2
        have haNotCut : a ∉ cut := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2
        have hAdjAW : G.Adj a w := (G.mem_neighborFinset a w).mp hw
        rcases mem_compVerts_iff.mp hwK with ⟨_, hEqW⟩
        apply haNotK
        refine mem_compVerts_iff.mpr ⟨haNotCut, ?_⟩
        rw [← hEqW]
        exact ConnectedComponent.eq.mpr
          (Adj.reachable (G := G.induce {x : V | x ∉ cut}) hAdjAW)
    have hSumRestGe : outRest.card * degBound ≤ ∑ a ∈ outRest, G.degree a := by
      calc
        outRest.card * degBound = ∑ _a ∈ outRest, degBound := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ outRest, G.degree a := Finset.sum_le_sum fun a _ => hDeg a
    have hCutPos : 1 ≤ cut.card := Finset.card_pos.mpr hCrit.nonempty
    have hNatBound :
        crossEdgeCount G cliqueCand cut + (cut.card - 1) * degBound ≤
          crossEdgeCount G outSet cut + (tRest ^ 2 + tRest) := by
      have hMul : (cut.card - 1) * degBound ≤ outRest.card * degBound :=
        Nat.mul_le_mul_right degBound hOutRestCardGe
      omega
    have hQBound :
        (crossEdgeCount G cliqueCand cut : ℚ) + ((cut.card : ℚ) - 1) * (degBound : ℚ) ≤
          (crossEdgeCount G outSet cut : ℚ) + ((tRest : ℚ) ^ 2 + (tRest : ℚ)) := by
      have hCast : ((cut.card - 1 : ℕ) : ℚ) = (cut.card : ℚ) - 1 := by
        exact Nat.cast_sub hCutPos
      have hQ : (crossEdgeCount G cliqueCand cut : ℚ) +
          ((cut.card - 1 : ℕ) : ℚ) * (degBound : ℚ) ≤
          (crossEdgeCount G outSet cut : ℚ) + ((tRest : ℚ) ^ 2 + (tRest : ℚ)) := by
        exact_mod_cast hNatBound
      rwa [hCast] at hQ
    have hCutSubPos : (0 : ℚ) ≤ (cut.card : ℚ) - 1 := by
      have hC : (1 : ℚ) ≤ (cut.card : ℚ) := by exact_mod_cast hCutPos
      linarith only [hC]
    have hDegMul : ((cut.card : ℚ) - 1) * ((33 / 100 : ℚ) * nQ + 6) ≤
        ((cut.card : ℚ) - 1) * (degBound : ℚ) := mul_le_mul_of_nonneg_left hDegRat hCutSubPos
    have hPolyBound :
        upperLeftPoly (33 / 100 : ℚ) beta - beta * (33 / 100 : ℚ) < (5232 / 1000000 : ℚ) := by
      unfold upperLeftPoly
      have hProd : (0 : ℚ) < 3 * (43 / 125 - beta) * (47 / 125 - beta) := by
        have hA : (0 : ℚ) < 43 / 125 - beta := by linarith only [hBetaHi]
        have hB : (0 : ℚ) < 47 / 125 - beta := by linarith only [hBetaHi]
        nlinarith only [hA, hB]
      nlinarith only [hProd]
    have hSqPos : (0 : ℚ) < nQ ^ 2 := by positivity
    have hQuadTerm :
        upperLeftPoly (33 / 100 : ℚ) beta * nQ ^ 2 - beta * (33 / 100 : ℚ) * nQ ^ 2 <
          (5232 / 1000000 : ℚ) * nQ ^ 2 := by
      nlinarith only [hPolyBound, hSqPos]
    have hTRestSq : (tRest : ℚ) ^ 2 < (13456 / 100000000 : ℚ) * nQ ^ 2 := by
      have hNonneg : (0 : ℚ) ≤ (tRest : ℚ) := Nat.cast_nonneg _
      nlinarith only [hTRestLt, hNonneg, hNPos]
    have hLinNeg : (-6 * beta + 33 / 100 : ℚ) * nQ + (tRest : ℚ) + 6 < 0 := by
      nlinarith only [hBetaLo, hTRestLt, hNGe]
    have hExpand :
        ((cut.card : ℚ) - 1) * ((33 / 100 : ℚ) * nQ + 6) =
          beta * (33 / 100 : ℚ) * nQ ^ 2 - (-6 * beta + 33 / 100 : ℚ) * nQ - 6 := by
      rw [hCutEqBeta]
      ring
    nlinarith only [hQBound, hDegMul, hCrossUp, hQuadTerm, hTRestSq, hLinNeg, hExpand, hSqPos]
  let heavyCut : Finset V :=
    cut.filter fun b => (5 / 100 : ℚ) * nQ ≤ ((G.neighborFinset b ∩ cliqueCand).card : ℚ)
  have hHeavyLt : (heavyCut.card : ℚ) < (1074 / 10000 : ℚ) * nQ := by
    have hSumLe :
        (heavyCut.card : ℚ) * ((5 / 100 : ℚ) * nQ) ≤ (crossEdgeCount G cliqueCand cut : ℚ) := by
      rw [crossEdgeCount_comm]
      unfold crossEdgeCount
      rw [cast_sum_rat]
      calc
        (heavyCut.card : ℚ) * ((5 / 100 : ℚ) * nQ)
            = ∑ _b ∈ heavyCut, ((5 / 100 : ℚ) * nQ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ heavyCut, ((G.neighborFinset b ∩ cliqueCand).card : ℚ) :=
            Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
        _ ≤ ∑ b ∈ cut, ((G.neighborFinset b ∩ cliqueCand).card : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ cut)
              (fun _ _ _ => Nat.cast_nonneg _)
    nlinarith only [hSumLe, hCrossKCutLt, hNPos]
  -- Outer components in `G - (cliqueCand ∪ cutAlt)`.
  let outerCut : Finset V := cliqueCand ∪ cutAlt
  have hOuterCompGe :
      (cutAlt ∩ cliqueCand).card + 1 ≤ compCount G outerCut + (cliqueCand \ cutAlt).card := by
    have hAdd := compCount_le_add_sdiff (G.deleteEdges {s(uAlt, vAlt)})
      (show cutAlt ⊆ cliqueCand ∪ cutAlt from Finset.subset_union_right)
    have hDiffEq : (cliqueCand ∪ cutAlt) \ cutAlt = cliqueCand \ cutAlt := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hAgree : compCount (G.deleteEdges {s(uAlt, vAlt)}) outerCut = compCount G outerCut := by
      refine compCount_congr_outside fun a b ha hb => ?_
      rw [deleteEdges_singleton_adj]
      refine ⟨fun h => h.1, fun hAdj => ⟨hAdj, ?_⟩⟩
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha (Finset.mem_union_left _ huAltK)
      · exact ha (Finset.mem_union_left _ hvAltK)
    rw [hCritAlt.del_comp_eq, hDiffEq] at hAdd
    change cutAlt.card + 1 ≤ compCount (G.deleteEdges {s(uAlt, vAlt)}) outerCut +
      (cliqueCand \ cutAlt).card at hAdd
    rw [hAgree] at hAdd
    have hInLe : (cutAlt ∩ cliqueCand).card ≤ cutAlt.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  let goodComps : Finset (G.induce {w : V | w ∉ outerCut}).ConnectedComponent :=
    Finset.univ.filter fun comp => Disjoint (compVerts G outerCut comp) heavyCut
  let badComps : Finset (G.induce {w : V | w ∉ outerCut}).ConnectedComponent :=
    Finset.univ \ goodComps
  have hBadLe : badComps.card ≤ heavyCut.card := by
    refine card_comps_le_card_of_hit badComps heavyCut fun comp hComp => ?_
    have hNotGood : comp ∉ goodComps := (Finset.mem_sdiff.mp hComp).2
    have hNotDisj : ¬ Disjoint (compVerts G outerCut comp) heavyCut := fun hD =>
      hNotGood (Finset.mem_filter.mpr ⟨Finset.mem_univ comp, hD⟩)
    rw [Finset.disjoint_iff_inter_eq_empty] at hNotDisj
    exact Finset.nonempty_iff_ne_empty.mpr hNotDisj
  have hGoodBadSum : goodComps.card + badComps.card = compCount G outerCut := by
    rw [compCount_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ goodComps)]
  have hGoodGt : (781 / 10000 : ℚ) * nQ < (goodComps.card : ℚ) := by
    have hNat : (cutAlt ∩ cliqueCand).card + 1 ≤
        goodComps.card + heavyCut.card + (cliqueCand \ cutAlt).card := by omega
    have hQ : ((cutAlt ∩ cliqueCand).card : ℚ) + 1 ≤
        (goodComps.card : ℚ) + (heavyCut.card : ℚ) + ((cliqueCand \ cutAlt).card : ℚ) := by
      exact_mod_cast hNat
    linarith only [hQ, hCutInKGt, hHeavyLt, hKSdiffQ, hNGe]
  have hGoodNe : goodComps.Nonempty := by
    rw [← Finset.card_pos]
    have hPos : (0 : ℚ) < (goodComps.card : ℚ) := by linarith only [hGoodGt, hNPos]
    exact_mod_cast hPos
  obtain ⟨compSmall, hCompSmallMem, hCompSmallMin⟩ :=
    Finset.exists_min_image goodComps (fun comp => (compVerts G outerCut comp).card) hGoodNe
  let smallCompVerts : Finset V := compVerts G outerCut compSmall
  have hSmallVertsLe : smallCompVerts.card ≤ 9 := by
    have hSumGood :
        ∑ comp ∈ goodComps, (compVerts G outerCut comp).card ≤ Fintype.card V - cliqueCand.card := by
      have hDisj : Set.PairwiseDisjoint (↑goodComps) (compVerts G outerCut) := by
        intro compA _ compB _ hne
        exact disjoint_compVerts hne
      rw [← Finset.card_biUnion hDisj]
      have hSub : goodComps.biUnion (compVerts G outerCut) ⊆ Finset.univ \ cliqueCand := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨comp, _, hwC⟩
        have hwNotO := not_mem_cut_of_mem_compVerts hwC
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwK => hwNotO (Finset.mem_union_left _ hwK)⟩
      calc
        (goodComps.biUnion (compVerts G outerCut)).card ≤ (Finset.univ \ cliqueCand).card :=
          Finset.card_le_card hSub
        _ = Fintype.card V - cliqueCand.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hProdNat : goodComps.card * smallCompVerts.card + cliqueCand.card ≤ Fintype.card V := by
      have hLe : goodComps.card * smallCompVerts.card ≤
          ∑ comp ∈ goodComps, (compVerts G outerCut comp).card := by
        calc
          goodComps.card * smallCompVerts.card = ∑ _comp ∈ goodComps, smallCompVerts.card := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ comp ∈ goodComps, (compVerts G outerCut comp).card :=
            Finset.sum_le_sum fun comp hComp => hCompSmallMin comp hComp
      have hKLe : cliqueCand.card ≤ Fintype.card V := Finset.card_le_univ cliqueCand
      omega
    have hProdQ : (goodComps.card : ℚ) * (smallCompVerts.card : ℚ) + (tMax : ℚ) + 1 ≤ nQ := by
      dsimp [nQ, tMax]
      exact_mod_cast (by omega : goodComps.card * smallCompVerts.card + (cliqueCand.card - 1) + 1 ≤
        Fintype.card V)
    have hLtTen : (smallCompVerts.card : ℚ) < 10 := by
      have hNonneg : (0 : ℚ) ≤ (smallCompVerts.card : ℚ) := Nat.cast_nonneg _
      nlinarith only [hProdQ, hGoodGt, hTMaxGt, hNonneg, hNPos]
    have hNatLt : smallCompVerts.card < 10 := by exact_mod_cast hLtTen
    omega
  -- Pick any vertex `z ∈ smallCompVerts` and derive a degree contradiction.
  obtain ⟨z, hzMem⟩ := compVerts_nonempty compSmall
  have hzNotOuter : z ∉ outerCut := not_mem_cut_of_mem_compVerts hzMem
  have hzNotK : z ∉ cliqueCand := fun h => hzNotOuter (Finset.mem_union_left _ h)
  have hDegZIntoK : ((G.neighborFinset z ∩ cliqueCand).card : ℚ) < (5 / 100 : ℚ) * nQ := by
    by_cases hzCut : z ∈ cut
    · have hDisjHeavy : Disjoint smallCompVerts heavyCut :=
        (Finset.mem_filter.mp hCompSmallMem).2
      have hzNotHeavy : z ∉ heavyCut := Finset.disjoint_left.mp hDisjHeavy hzMem
      by_contra hGe
      push Not at hGe
      exact hzNotHeavy (Finset.mem_filter.mpr ⟨hzCut, hGe⟩)
    · have hEmpty : G.neighborFinset z ∩ cliqueCand = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwN, hwK⟩
        have hAdjZW : G.Adj z w := (G.mem_neighborFinset z w).mp hwN
        rcases mem_compVerts_iff.mp hwK with ⟨_, hEqW⟩
        apply hzNotK
        refine mem_compVerts_iff.mpr ⟨hzCut, ?_⟩
        rw [← hEqW]
        exact ConnectedComponent.eq.mpr
          (Adj.reachable (G := G.induce {x : V | x ∉ cut}) hAdjZW)
      rw [hEmpty]
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith only [hNPos]
  have hNbrZSub :
      G.neighborFinset z ⊆ smallCompVerts.erase z ∪ (cutAlt \ cliqueCand) ∪
        (G.neighborFinset z ∩ cliqueCand) := by
    intro w hw
    have hMem := neighborFinset_subset_compVerts_union_cut hzMem hw
    rcases Finset.mem_union.mp hMem with hwS | hwO
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwS)
    · by_cases hwK : w ∈ cliqueCand
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwK⟩)
      · rcases Finset.mem_union.mp hwO with hwK' | hwAlt
        · exact absurd hwK' hwK
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwAlt, hwK⟩))
  have hDegZUb :
      degBound ≤ (smallCompVerts.card - 1) + (cutAlt \ cliqueCand).card +
        (G.neighborFinset z ∩ cliqueCand).card := by
    have hD := hDeg z
    rw [← G.card_neighborFinset_eq_degree z] at hD
    have hCard := Finset.card_le_card hNbrZSub
    have hUnionOuter := Finset.card_union_le (smallCompVerts.erase z ∪ (cutAlt \ cliqueCand))
      (G.neighborFinset z ∩ cliqueCand)
    have hUnionInner := Finset.card_union_le (smallCompVerts.erase z) (cutAlt \ cliqueCand)
    have hzS : z ∈ smallCompVerts := hzMem
    rw [Finset.card_erase_of_mem hzS] at hUnionInner
    omega
  have hDegZUbQ :
      (degBound : ℚ) ≤ 8 + ((cutAlt \ cliqueCand).card : ℚ) +
        ((G.neighborFinset z ∩ cliqueCand).card : ℚ) := by
    have hNat : degBound ≤ 8 + (cutAlt \ cliqueCand).card +
        (G.neighborFinset z ∩ cliqueCand).card := by omega
    exact_mod_cast hNat
  linarith only [hDegZUbQ, hDegRat, hCutOutKLt, hDegZIntoK, hNGe]

end LowBetaCorner

section HighBetaCorner

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **High-Beta Corner Elimination:** For `n ≥ 300` and `degBound ≥ (33/100) * n + 6`, no critical
cut can have normalized size `beta > 123/250`. -/
theorem absurd_high_beta_corner {G : SimpleGraph V} [DecidableRel G.Adj]
    {degBound : ℕ} {u v : V} {cut : Finset V}
    (hMin : IsMinimallyUnitTough G)
    (hDeg : ∀ w : V, degBound ≤ G.degree w)
    (hCardLarge : 300 ≤ Fintype.card V)
    (hDegBound : 33 * Fintype.card V + 600 ≤ 100 * degBound)
    (hCrit : IsCriticalCut G u v cut)
    (hBounds : CutCountingBounds G cut (33 / 100 : ℚ))
    (hBetaLo : (123 / 250 : ℚ) < (cut.card : ℚ) / (Fintype.card V : ℚ)) :
    False := by
  classical
  set nQ : ℚ := (Fintype.card V : ℚ)
  set beta : ℚ := (cut.card : ℚ) / nQ
  set lam : ℚ := 1 / 2 - beta
  have hNGe : (300 : ℚ) ≤ nQ := by
    dsimp [nQ]
    exact_mod_cast hCardLarge
  have hNPos : (0 : ℚ) < nQ := by linarith only [hNGe]
  have hCutEqBeta : (cut.card : ℚ) = beta * nQ := by
    dsimp [beta]
    field_simp [ne_of_gt hNPos]
  have hBetaHi : beta < 1 / 2 := hBounds.beta_lt_half
  have hLamPos : (0 : ℚ) < lam := by dsimp [lam]; linarith only [hBetaHi]
  have hLamLt : lam < (1 / 125 : ℚ) := by dsimp [lam]; linarith only [hBetaLo]
  have hDegRat : (33 / 100 : ℚ) * nQ + 6 ≤ (degBound : ℚ) := by
    have hQ : 33 * nQ + 600 ≤ 100 * (degBound : ℚ) := by
      dsimp [nQ]
      exact_mod_cast hDegBound
    linarith only [hQ]
  have hLargeDeg : Fintype.card V + 20 < 4 * degBound := by omega
  let outSet : Finset V := Finset.univ \ cut
  have hOutCard : outSet.card + cut.card = Fintype.card V := by
    dsimp [outSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hLe := Finset.card_le_univ cut
    omega
  -- Split `outSet` into isolated components (`singles`) and non-isolated components (`nonSingles`).
  let singleComps : Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
    Finset.univ.filter fun comp => (compVerts G cut comp).card = 1
  let multiComps : Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
    Finset.univ.filter fun comp => 2 ≤ (compVerts G cut comp).card
  let singles : Finset V := singleComps.biUnion (compVerts G cut)
  let nonSingles : Finset V := outSet \ singles
  have hSinglesSubOut : singles ⊆ outSet := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨comp, _, hwC⟩
    exact compVerts_subset_sdiff comp hwC
  have hNonSinglesEq : nonSingles = multiComps.biUnion (compVerts G cut) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      nonSingles, outSet, singles, singleComps, multiComps, mem_compVerts_iff]
    constructor
    · rintro ⟨hwCut, hNotS⟩
      let compW := (G.induce {x : V | x ∉ cut}).connectedComponentMk ⟨w, hwCut⟩
      refine ⟨compW, ?_, hwCut, rfl⟩
      have hPos := card_compVerts_pos compW
      by_contra hLt
      exact hNotS ⟨compW, by omega, hwCut, rfl⟩
    · rintro ⟨comp, hGe, hwCut, hEq⟩
      refine ⟨hwCut, ?_⟩
      rintro ⟨comp', hEqCard, _, hEq'⟩
      have hSame : comp = comp' := hEq.symm.trans hEq'
      subst hSame
      omega
  have hNonSinglesUb : (nonSingles.card : ℚ) ≤ 4 * lam * nQ := by
    have hDisj : Set.PairwiseDisjoint (↑multiComps) (compVerts G cut) := by
      intro compA _ compB _ hne
      exact disjoint_compVerts hne
    have hNat : nonSingles.card ≤ 2 * (Fintype.card V - 2 * cut.card) := by
      rw [hNonSinglesEq, Finset.card_biUnion hDisj]
      have hExcess := sum_compVerts_excess G cut
      rw [hCrit.comp_eq] at hExcess
      calc
        ∑ comp ∈ multiComps, (compVerts G cut comp).card
            ≤ ∑ comp ∈ multiComps, 2 * ((compVerts G cut comp).card - 1) := by
              refine Finset.sum_le_sum fun comp hComp => ?_
              have hGe : 2 ≤ (compVerts G cut comp).card := (Finset.mem_filter.mp hComp).2
              omega
        _ = 2 * ∑ comp ∈ multiComps, ((compVerts G cut comp).card - 1) := by
              rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ comp : (G.induce {w : V | w ∉ cut}).ConnectedComponent,
              ((compVerts G cut comp).card - 1) :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
        _ = 2 * (Fintype.card V - 2 * cut.card) := by omega
    have hHalfNat : 2 * cut.card + 1 ≤ Fintype.card V := card_le_of_critical_cut hCrit
    have hQ : (nonSingles.card : ℚ) ≤ 2 * (nQ - 2 * (cut.card : ℚ)) := by
      have hCast : ((Fintype.card V - 2 * cut.card : ℕ) : ℚ) = nQ - 2 * (cut.card : ℚ) := by
        dsimp [nQ]
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hNatQ : (nonSingles.card : ℚ) ≤ 2 * ((Fintype.card V - 2 * cut.card : ℕ) : ℚ) := by
        exact_mod_cast hNat
      rwa [hCast] at hNatQ
    dsimp [lam]
    linarith only [hQ, hCutEqBeta]
  have hSinglesLe : (singles.card : ℚ) ≤ (1 / 2 + lam) * nQ := by
    have hLe : singles.card + cut.card ≤ Fintype.card V := by
      have hS := Finset.card_le_card hSinglesSubOut
      omega
    have hQ : (singles.card : ℚ) + (cut.card : ℚ) ≤ nQ := by
      dsimp [nQ]
      exact_mod_cast hLe
    dsimp [lam]
    linarith only [hQ, hCutEqBeta]
  -- Every vertex in `singles` has all its neighbors inside `cut`.
  have hSingleNbrSubCut : ∀ a ∈ singles, G.neighborFinset a ⊆ cut := by
    intro a ha w hw
    rcases Finset.mem_biUnion.mp ha with ⟨comp, hComp, haC⟩
    have hUnit : (compVerts G cut comp).card = 1 := (Finset.mem_filter.mp hComp).2
    have hMem := neighborFinset_subset_compVerts_union_cut haC hw
    rcases Finset.mem_union.mp hMem with hwE | hwCut
    · exfalso
      have hCardE : ((compVerts G cut comp).erase a).card = 0 := by
        rw [Finset.card_erase_of_mem haC]
        omega
      rw [Finset.card_eq_zero] at hCardE
      rw [hCardE] at hwE
      exact Finset.notMem_empty w hwE
    · exact hwCut
  have hSingleDegCut : ∀ a ∈ singles, degBound ≤ (G.neighborFinset a ∩ cut).card := by
    intro a ha
    have hEq : G.neighborFinset a ∩ cut = G.neighborFinset a :=
      Finset.inter_eq_left.mpr (hSingleNbrSubCut a ha)
    rw [hEq, G.card_neighborFinset_eq_degree a]
    exact hDeg a
  -- Deficit counting on `cut` yields a nonempty `highCut` with large degree into `singles`.
  have hGeSplit : splitBeta (33 / 100 : ℚ) ≤ beta := by
    unfold splitBeta
    linarith only [hBetaLo]
  have hDegAllB : ∀ b ∈ cut, ((G.neighborFinset b ∩ outSet).card : ℚ) ≤ (34 / 100 : ℚ) * nQ := by
    intro b hb
    have hB := hBounds.deg_into_outside_le_of_ge_split hGeSplit b hb
    have hId : (1 - 2 * (33 / 100 : ℚ)) = (34 / 100 : ℚ) := by norm_num
    rwa [hId] at hB
  let lowCut : Finset V :=
    cut.filter fun b => ((G.neighborFinset b ∩ outSet).card : ℚ) < (29 / 100 : ℚ) * nQ
  let highCut : Finset V := cut \ lowCut
  have hLowCardUb : (lowCut.card : ℚ) ≤ (1 / 10 - (67 / 5) * lam + 80 * lam ^ 2) * nQ := by
    have hDeficitSum :
        ∑ b ∈ cut, ((34 / 100 : ℚ) * nQ - ((G.neighborFinset b ∩ outSet).card : ℚ)) ≤
          (1 / 200 - (67 / 100) * lam + 4 * lam ^ 2) * nQ ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← cast_sum_rat]
      have hCrossComm :
          ∑ b ∈ cut, (G.neighborFinset b ∩ outSet).card = crossEdgeCount G outSet cut := by
        rw [crossEdgeCount_comm]
        rfl
      rw [hCrossComm]
      have hLow := hBounds.lower_le_cross
      unfold lowerPoly at hLow
      have hId :
          beta * ((34 / 100 : ℚ) * nQ) * nQ -
            ((1 - beta) * (33 / 100 : ℚ) - (1 - 2 * beta) ^ 2) * nQ ^ 2 =
          (1 / 200 - (67 / 100 : ℚ) * lam + 4 * lam ^ 2) * nQ ^ 2 := by
        dsimp [lam]
        ring
      have hMul : (cut.card : ℚ) * ((34 / 100 : ℚ) * nQ) = beta * ((34 / 100 : ℚ) * nQ) * nQ := by
        rw [hCutEqBeta]
        ring
      linarith only [hLow, hId, hMul]
    have hLowContrib :
        (lowCut.card : ℚ) * ((5 / 100 : ℚ) * nQ) ≤
          ∑ b ∈ cut, ((34 / 100 : ℚ) * nQ - ((G.neighborFinset b ∩ outSet).card : ℚ)) := by
      calc
        (lowCut.card : ℚ) * ((5 / 100 : ℚ) * nQ)
            = ∑ _b ∈ lowCut, ((5 / 100 : ℚ) * nQ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ lowCut, ((34 / 100 : ℚ) * nQ - ((G.neighborFinset b ∩ outSet).card : ℚ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hLt := (Finset.mem_filter.mp hb).2
            linarith only [hLt]
        _ ≤ ∑ b ∈ cut, ((34 / 100 : ℚ) * nQ - ((G.neighborFinset b ∩ outSet).card : ℚ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ cut) fun b hb _ => by
              linarith only [hDegAllB b hb]
    nlinarith only [hLowContrib, hDeficitSum, hNPos]
  have hHighNe : highCut.Nonempty := by
    have hLowLeTenth : (lowCut.card : ℚ) ≤ (1 / 10 : ℚ) * nQ := by
      have hQuadNeg : -(67 / 5 : ℚ) * lam + 80 * lam ^ 2 ≤ 0 := by
        nlinarith only [hLamPos, hLamLt]
      have hNeg : (-(67 / 5 : ℚ) * lam + 80 * lam ^ 2) * nQ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hQuadNeg (le_of_lt hNPos)
      linarith only [hLowCardUb, hNeg]
    have hLowLtCut : lowCut.card < cut.card := by
      have hQ : (lowCut.card : ℚ) < (cut.card : ℚ) := by
        nlinarith only [hLowLeTenth, hBetaLo, hCutEqBeta, hNPos]
      exact_mod_cast hQ
    have hLowSubCut : lowCut ⊆ cut := Finset.filter_subset _ cut
    rw [← Finset.card_pos]
    dsimp [highCut]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLowSubCut]
    omega
  set dHigh : ℚ := (29 / 100 - 4 * lam) * nQ
  have hHighDegSingles : ∀ b ∈ highCut, dHigh ≤ ((G.neighborFinset b ∩ singles).card : ℚ) := by
    intro b hb
    have hbCut : b ∈ cut := (Finset.mem_sdiff.mp hb).1
    have hbNotLow : b ∉ lowCut := (Finset.mem_sdiff.mp hb).2
    have hGeOut : (29 / 100 : ℚ) * nQ ≤ ((G.neighborFinset b ∩ outSet).card : ℚ) := by
      by_contra hLt
      push Not at hLt
      exact hbNotLow (Finset.mem_filter.mpr ⟨hbCut, hLt⟩)
    have hSplitOut : G.neighborFinset b ∩ outSet ⊆ (G.neighborFinset b ∩ singles) ∪ nonSingles := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwO⟩
      by_cases hwS : w ∈ singles
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwN, hwS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwO, hwS⟩)
    have hNat : (G.neighborFinset b ∩ outSet).card ≤
        (G.neighborFinset b ∩ singles).card + nonSingles.card :=
      (Finset.card_le_card hSplitOut).trans (Finset.card_union_le _ _)
    have hQ : ((G.neighborFinset b ∩ outSet).card : ℚ) ≤
        ((G.neighborFinset b ∩ singles).card : ℚ) + (nonSingles.card : ℚ) := by exact_mod_cast hNat
    dsimp [dHigh]
    linarith only [hGeOut, hQ, hNonSinglesUb]
  -- Pick `bHigh ∈ highCut` and a neighbor `aHigh ∈ singles`.
  rcases hHighNe with ⟨bHigh, hbHigh⟩
  have hbHighCut : bHigh ∈ cut := (Finset.mem_sdiff.mp hbHigh).1
  have hNbrHighNe : (G.neighborFinset bHigh ∩ singles).Nonempty := by
    rw [← Finset.card_pos]
    have hPos : (0 : ℚ) < ((G.neighborFinset bHigh ∩ singles).card : ℚ) := by
      have hD := hHighDegSingles bHigh hbHigh
      have hDPos : (0 : ℚ) < dHigh := by
        dsimp [dHigh]
        nlinarith only [hLamLt, hNPos]
      linarith only [hD, hDPos]
    exact_mod_cast hPos
  rcases hNbrHighNe with ⟨aHigh, haHighMem⟩
  have haHighSingles : aHigh ∈ singles := (Finset.mem_inter.mp haHighMem).2
  have hAdjAB : G.Adj aHigh bHigh :=
    ((G.mem_neighborFinset bHigh aHigh).mp (Finset.mem_inter.mp haHighMem).1).symm
  -- Secondary critical cut `cutAlt` for the edge `s(aHigh, bHigh)`.
  obtain ⟨cutAlt, hCritAlt⟩ := exists_critical_cut (by omega) hMin hAdjAB
  have hCutAltGe : degBound ≤ cutAlt.card + 2 :=
    critical_cut_ge_deg_sub_pair hMin hDeg hLargeDeg hAdjAB hCritAlt
  have hCutAltSuccGe : (33 / 100 : ℚ) * nQ + 5 ≤ (cutAlt.card : ℚ) + 1 := by
    have hQ : (degBound : ℚ) ≤ (cutAlt.card : ℚ) + 2 := by exact_mod_cast hCutAltGe
    linarith only [hQ, hDegRat]
  let cutA : Finset V := cutAlt ∩ singles
  let cutB : Finset V := cutAlt ∩ cut
  let cutRest : Finset V := cutAlt ∩ nonSingles
  have hDisjSC : Disjoint singles cut :=
    Disjoint.mono hSinglesSubOut le_rfl Finset.sdiff_disjoint
  have hDisjSN : Disjoint singles nonSingles := Finset.disjoint_sdiff
  have hDisjCN : Disjoint cut nonSingles :=
    Disjoint.mono le_rfl Finset.sdiff_subset Finset.sdiff_disjoint.symm
  have hCutAltSplitCard : cutAlt.card = cutA.card + cutB.card + cutRest.card := by
    have hEq : cutAlt = cutA ∪ cutB ∪ cutRest := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        cutA, cutB, cutRest, nonSingles, outSet]
      tauto
    have hDab : Disjoint cutA cutB :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjSC
    have hDabr : Disjoint (cutA ∪ cutB) cutRest := by
      rw [Finset.disjoint_union_left]
      exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjSN,
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjCN⟩
    conv_lhs => rw [hEq]
    rw [Finset.card_union_of_disjoint hDabr, Finset.card_union_of_disjoint hDab]
  -- Components of `(G - s(aHigh, bHigh)) - cutAlt` containing `aHigh` and `bHigh`.
  let compA := ((G.deleteEdges {s(aHigh, bHigh)}).induce {w : V | w ∉ cutAlt}).connectedComponentMk
    ⟨aHigh, hCritAlt.left_not_mem⟩
  let compB := ((G.deleteEdges {s(aHigh, bHigh)}).induce {w : V | w ∉ cutAlt}).connectedComponentMk
    ⟨bHigh, hCritAlt.right_not_mem⟩
  have hCompNe : compA ≠ compB := fun hEq => hCritAlt.separated (ConnectedComponent.exact hEq)
  let vertsA : Finset V := compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt compA
  let vertsB : Finset V := compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt compB
  let reachA : Finset V := (G.neighborFinset aHigh ∩ cut) \ (cutB ∪ {bHigh})
  let reachB : Finset V := (G.neighborFinset bHigh ∩ singles) \ (cutA ∪ {aHigh})
  let remA : Finset V := singles \ (cutA ∪ reachB ∪ {aHigh})
  let remB : Finset V := cut \ (cutB ∪ reachA ∪ {bHigh})
  have hReachASubVertsA : reachA ⊆ vertsA := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNot⟩
    have hAdjAW : G.Adj aHigh w := (G.mem_neighborFinset aHigh w).mp (Finset.mem_inter.mp hwN).1
    have hwCut : w ∈ cut := (Finset.mem_inter.mp hwN).2
    have hwNotAlt : w ∉ cutAlt := fun h =>
      hwNot (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hwCut⟩))
    have hwb : w ≠ bHigh := fun h =>
      hwNot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
    have hAdjDel : (G.deleteEdges {s(aHigh, bHigh)}).Adj aHigh w := by
      rw [deleteEdges_singleton_adj]
      refine ⟨hAdjAW, ?_⟩
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, hW⟩ | ⟨hAB, _⟩
      · exact hwb hW
      · exact hAdjAB.ne hAB
    refine mem_compVerts_iff.mpr ⟨hwNotAlt, ?_⟩
    exact ConnectedComponent.eq.mpr
      (Adj.reachable (G := (G.deleteEdges {s(aHigh, bHigh)}).induce {t : V | t ∉ cutAlt})
        hAdjDel.symm)
  have hReachBSubVertsB : reachB ⊆ vertsB := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNot⟩
    have hAdjBW : G.Adj bHigh w := (G.mem_neighborFinset bHigh w).mp (Finset.mem_inter.mp hwN).1
    have hwS : w ∈ singles := (Finset.mem_inter.mp hwN).2
    have hwNotAlt : w ∉ cutAlt := fun h =>
      hwNot (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hwS⟩))
    have hwa : w ≠ aHigh := fun h =>
      hwNot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
    have hAdjDel : (G.deleteEdges {s(aHigh, bHigh)}).Adj bHigh w := by
      rw [deleteEdges_singleton_adj]
      refine ⟨hAdjBW, ?_⟩
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hBA, _⟩ | ⟨_, hW⟩
      · exact hAdjAB.ne hBA.symm
      · exact hwa hW
    refine mem_compVerts_iff.mpr ⟨hwNotAlt, ?_⟩
    exact ConnectedComponent.eq.mpr
      (Adj.reachable (G := (G.deleteEdges {s(aHigh, bHigh)}).induce {t : V | t ∉ cutAlt})
        hAdjDel.symm)
  -- Cardinality upper bounds on `remA` and `remB`.
  have hRemAUb : (remA.card : ℚ) ≤ (21 / 100 + 5 * lam) * nQ := by
    have hCoverSub : cutA ∪ reachB ∪ {aHigh} ⊆ singles := by
      intro w hw
      rcases Finset.mem_union.mp hw with hL | hR
      · rcases Finset.mem_union.mp hL with hCA | hRB
        · exact (Finset.mem_inter.mp hCA).2
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hRB).1).2
      · rw [Finset.mem_singleton.mp hR]
        exact haHighSingles
    have hNbrSub : G.neighborFinset bHigh ∩ singles ⊆ cutA ∪ reachB ∪ {aHigh} := by
      intro w hw
      by_cases hIn : w ∈ cutA ∪ {aHigh}
      · rcases Finset.mem_union.mp hIn with hCA | hA
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hCA)
        · exact Finset.mem_union_right _ hA
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hIn⟩))
    have hNat : remA.card + (G.neighborFinset bHigh ∩ singles).card ≤ singles.card := by
      have hSdiff : remA.card = singles.card - (cutA ∪ reachB ∪ {aHigh}).card := by
        dsimp [remA]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCoverSub]
      have hLeNbr := Finset.card_le_card hNbrSub
      have hLeCov := Finset.card_le_card hCoverSub
      omega
    have hQ : (remA.card : ℚ) + ((G.neighborFinset bHigh ∩ singles).card : ℚ) ≤
        (singles.card : ℚ) := by exact_mod_cast hNat
    have hH := hHighDegSingles bHigh hbHigh
    dsimp [dHigh] at hH
    linarith only [hQ, hH, hSinglesLe]
  have hRemBUb : (remB.card : ℚ) ≤ (17 / 100 - lam) * nQ - 6 := by
    have hCoverSub : cutB ∪ reachA ∪ {bHigh} ⊆ cut := by
      intro w hw
      rcases Finset.mem_union.mp hw with hL | hR
      · rcases Finset.mem_union.mp hL with hCB | hRA
        · exact (Finset.mem_inter.mp hCB).2
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hRA).1).2
      · rw [Finset.mem_singleton.mp hR]
        exact hbHighCut
    have hNbrSub : G.neighborFinset aHigh ∩ cut ⊆ cutB ∪ reachA ∪ {bHigh} := by
      intro w hw
      by_cases hIn : w ∈ cutB ∪ {bHigh}
      · rcases Finset.mem_union.mp hIn with hCB | hB
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hCB)
        · exact Finset.mem_union_right _ hB
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hIn⟩))
    have hNat : remB.card + degBound ≤ cut.card := by
      have hSdiff : remB.card = cut.card - (cutB ∪ reachA ∪ {bHigh}).card := by
        dsimp [remB]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCoverSub]
      have hD := hSingleDegCut aHigh haHighSingles
      have hLeNbr := Finset.card_le_card hNbrSub
      have hLeCov := Finset.card_le_card hCoverSub
      omega
    have hQ : (remB.card : ℚ) + (degBound : ℚ) ≤ (cut.card : ℚ) := by exact_mod_cast hNat
    dsimp [lam]
    linarith only [hQ, hDegRat, hCutEqBeta]
  -- Every component outside `{compA, compB}` lies inside `remA ∪ remB ∪ (nonSingles \ cutRest)`.
  let otherComps : Finset
      ((G.deleteEdges {s(aHigh, bHigh)}).induce {w : V | w ∉ cutAlt}).ConnectedComponent :=
    (Finset.univ.erase compA).erase compB
  have hOtherCard : otherComps.card + 2 = cutAlt.card + 1 := by
    have hBMem : compB ∈ Finset.univ.erase compA :=
      Finset.mem_erase.mpr ⟨hCompNe.symm, Finset.mem_univ compB⟩
    dsimp [otherComps]
    rw [Finset.card_erase_of_mem hBMem, Finset.card_erase_of_mem (Finset.mem_univ compA),
      Finset.card_univ, ← compCount_eq_fintype_card (G.deleteEdges {s(aHigh, bHigh)}) cutAlt,
      hCritAlt.del_comp_eq]
    have hPos : 1 ≤ cutAlt.card := Finset.card_pos.mpr hCritAlt.nonempty
    omega
  have hOtherSubVerts : ∀ comp ∈ otherComps,
      compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ⊆
        remA ∪ remB ∪ (nonSingles \ cutRest) := by
    intro comp hComp w hw
    have hNeB : comp ≠ compB := (Finset.mem_erase.mp hComp).1
    have hNeA : comp ≠ compA := (Finset.mem_erase.mp (Finset.mem_erase.mp hComp).2).1
    have hwNotAlt : w ∉ cutAlt := not_mem_cut_of_mem_compVerts hw
    have hwNotVertsA : w ∉ vertsA := Finset.disjoint_left.mp (disjoint_compVerts hNeA) hw
    have hwNotVertsB : w ∉ vertsB := Finset.disjoint_left.mp (disjoint_compVerts hNeB) hw
    have hwa : w ≠ aHigh := fun hEq =>
      hwNotVertsA (hEq ▸ mem_compVerts_iff.mpr ⟨hCritAlt.left_not_mem, rfl⟩)
    have hwb : w ≠ bHigh := fun hEq =>
      hwNotVertsB (hEq ▸ mem_compVerts_iff.mpr ⟨hCritAlt.right_not_mem, rfl⟩)
    by_cases hwS : w ∈ singles
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwS, ?_⟩))
      intro hBad
      rcases Finset.mem_union.mp hBad with hL | hR
      · rcases Finset.mem_union.mp hL with hCA | hRB
        · exact hwNotAlt (Finset.mem_inter.mp hCA).1
        · exact hwNotVertsB (hReachBSubVertsB hRB)
      · exact hwa (Finset.mem_singleton.mp hR)
    · by_cases hwCut : w ∈ cut
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwCut, ?_⟩))
        intro hBad
        rcases Finset.mem_union.mp hBad with hL | hR
        · rcases Finset.mem_union.mp hL with hCB | hRA
          · exact hwNotAlt (Finset.mem_inter.mp hCB).1
          · exact hwNotVertsA (hReachASubVertsA hRA)
        · exact hwb (Finset.mem_singleton.mp hR)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, fun hCR =>
          hwNotAlt (Finset.mem_inter.mp hCR).1⟩)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwCut⟩, hwS⟩
  have hCutABSumUb : (cutA.card : ℚ) + (cutB.card : ℚ) ≤ (38 / 100 + 8 * lam) * nQ - 5 := by
    have hHit := card_comps_le_card_of_hit otherComps (remA ∪ remB ∪ (nonSingles \ cutRest))
      fun comp hComp => by
        rcases compVerts_nonempty comp with ⟨w, hw⟩
        exact ⟨w, Finset.mem_inter.mpr ⟨hw, hOtherSubVerts comp hComp hw⟩⟩
    have hTargetLe :
        (remA ∪ remB ∪ (nonSingles \ cutRest)).card ≤
          remA.card + remB.card + (nonSingles.card - cutRest.card) := by
      have hUnionOuter := Finset.card_union_le (remA ∪ remB) (nonSingles \ cutRest)
      have hUnionInner := Finset.card_union_le remA remB
      have hSdiff : (nonSingles \ cutRest).card = nonSingles.card - cutRest.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
      omega
    have hCutRestLe : cutRest.card ≤ nonSingles.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hNat : cutA.card + cutB.card ≤ 1 + remA.card + remB.card + nonSingles.card := by omega
    have hQ : (cutA.card : ℚ) + (cutB.card : ℚ) ≤
        1 + (remA.card : ℚ) + (remB.card : ℚ) + (nonSingles.card : ℚ) := by exact_mod_cast hNat
    linarith only [hQ, hRemAUb, hRemBUb, hNonSinglesUb]
  -- Split on `min(cutA.card, cutB.card) ≤ (19/100 + 4*lam) * nQ - 5/2`.
  by_cases hSmallB : (cutB.card : ℚ) ≤ (19 / 100 + 4 * lam) * nQ - 5 / 2
  · -- Small-`cutB` branch: pack neighborhoods of `remA` representatives into `remB`.
    let hitA := otherComps.filter fun comp =>
      (compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remA).Nonempty
    let missA := otherComps \ hitA
    let usedB : Finset V :=
      hitA.biUnion fun comp => compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remB
    have hMarginPos : 1 ≤ degBound - cutB.card := by
      have hQ : (1 : ℚ) ≤ (degBound : ℚ) - (cutB.card : ℚ) := by
        nlinarith only [hDegRat, hSmallB, hLamLt, hNGe]
      have hLt : cutB.card < degBound := by
        have hQLt : (cutB.card : ℚ) < (degBound : ℚ) := by linarith only [hQ]
        exact_mod_cast hQLt
      omega
    have hUsedBGe : hitA.card * (degBound - cutB.card) ≤ usedB.card := by
      have hDisjUsed : Set.PairwiseDisjoint (↑hitA)
          (fun comp => compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remB) := by
        intro compX _ compY _ hNe
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (disjoint_compVerts hNe)
      rw [Finset.card_biUnion hDisjUsed]
      calc
        hitA.card * (degBound - cutB.card) = ∑ _comp ∈ hitA, (degBound - cutB.card) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ comp ∈ hitA, (compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remB).card := by
          refine Finset.sum_le_sum fun comp hComp => ?_
          have hCompO : comp ∈ otherComps := (Finset.mem_filter.mp hComp).1
          rcases (Finset.mem_filter.mp hComp).2 with ⟨x, hxMem⟩
          have hxComp := (Finset.mem_inter.mp hxMem).1
          have hxRemA := (Finset.mem_inter.mp hxMem).2
          have hxSingles : x ∈ singles := (Finset.mem_sdiff.mp hxRemA).1
          have hxNeA : x ≠ aHigh := fun hEq =>
            (Finset.mem_sdiff.mp hxRemA).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq))
          have hNbrSub : (G.neighborFinset x ∩ cut) \ cutB ⊆
              compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remB := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwNC, hwNotCB⟩
            have hAdjXW : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hwNC).1
            have hwCut : w ∈ cut := (Finset.mem_inter.mp hwNC).2
            have hwNotAlt : w ∉ cutAlt := fun h =>
              hwNotCB (Finset.mem_inter.mpr ⟨h, hwCut⟩)
            have hAdjDel : (G.deleteEdges {s(aHigh, bHigh)}).Adj x w := by
              rw [deleteEdges_singleton_adj]
              refine ⟨hAdjXW, ?_⟩
              intro hEq
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨hXA, _⟩ | ⟨hXB, _⟩
              · exact hxNeA hXA
              · exact Finset.disjoint_left.mp hDisjSC hxSingles (hXB ▸ hbHighCut)
            have hwComp : w ∈ compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp := by
              rcases mem_compVerts_iff.mp hxComp with ⟨_, hEqX⟩
              refine mem_compVerts_iff.mpr ⟨hwNotAlt, ?_⟩
              rw [← hEqX]
              exact ConnectedComponent.eq.mpr
                (Adj.reachable
                  (G := (G.deleteEdges {s(aHigh, bHigh)}).induce {t : V | t ∉ cutAlt}) hAdjDel.symm)
            have hwInTarget := hOtherSubVerts comp hCompO hwComp
            have hwRemB : w ∈ remB := by
              rcases Finset.mem_union.mp hwInTarget with hAB | hNS
              · rcases Finset.mem_union.mp hAB with hRA | hRB
                · exact absurd (Finset.mem_sdiff.mp hRA).1 (Finset.disjoint_right.mp hDisjSC hwCut)
                · exact hRB
              · exact absurd (Finset.mem_sdiff.mp hNS).1 (Finset.disjoint_left.mp hDisjCN hwCut)
            exact Finset.mem_inter.mpr ⟨hwComp, hwRemB⟩
          have hDegX := hSingleDegCut x hxSingles
          have hDiffGe : degBound - cutB.card ≤ ((G.neighborFinset x ∩ cut) \ cutB).card := by
            have hSdiff : ((G.neighborFinset x ∩ cut) \ cutB).card =
                (G.neighborFinset x ∩ cut).card - (cutB ∩ (G.neighborFinset x ∩ cut)).card :=
              Finset.card_sdiff
            have hILe : (cutB ∩ (G.neighborFinset x ∩ cut)).card ≤ cutB.card :=
              Finset.card_le_card Finset.inter_subset_left
            omega
          exact hDiffGe.trans (Finset.card_le_card hNbrSub)
    have hUsedBSub : usedB ⊆ remB := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨_, _, hwM⟩
      exact (Finset.mem_inter.mp hwM).2
    have hMissALe : missA.card ≤ (remB \ usedB).card + nonSingles.card := by
      have hHit := card_comps_le_card_of_hit missA ((remB \ usedB) ∪ nonSingles) fun comp hComp => by
        have hCompO : comp ∈ otherComps := (Finset.mem_sdiff.mp hComp).1
        have hNotHitA : comp ∉ hitA := (Finset.mem_sdiff.mp hComp).2
        rcases compVerts_nonempty comp with ⟨w, hw⟩
        refine ⟨w, Finset.mem_inter.mpr ⟨hw, ?_⟩⟩
        rcases Finset.mem_union.mp (hOtherSubVerts comp hCompO hw) with hAB | hNS
        · rcases Finset.mem_union.mp hAB with hRA | hRB
          · exfalso
            exact hNotHitA (Finset.mem_filter.mpr ⟨hCompO, w, Finset.mem_inter.mpr ⟨hw, hRA⟩⟩)
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hRB, fun hwUsed => ?_⟩)
            rcases Finset.mem_biUnion.mp hwUsed with ⟨comp', hComp', hwM⟩
            have hNe : comp ≠ comp' := fun hEq => hNotHitA (hEq ▸ hComp')
            exact Finset.disjoint_left.mp (disjoint_compVerts hNe) hw (Finset.mem_inter.mp hwM).1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hNS).1
      exact hHit.trans (Finset.card_union_le _ _)
    have hOtherSplit : hitA.card + missA.card = otherComps.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ otherComps)]
    have hRemBDiff : (remB \ usedB).card + usedB.card = remB.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsedBSub]
      have hLe := Finset.card_le_card hUsedBSub
      omega
    by_cases hHitEmpty : hitA.card = 0
    · have hNat : cutAlt.card + 1 ≤ 2 + remB.card + nonSingles.card := by omega
      have hQ : (cutAlt.card : ℚ) + 1 ≤ 2 + (remB.card : ℚ) + (nonSingles.card : ℚ) := by
        exact_mod_cast hNat
      nlinarith only [hQ, hCutAltSuccGe, hRemBUb, hNonSinglesUb, hLamLt, hNGe]
    · have hHitPos : 1 ≤ hitA.card := by omega
      have hReduce : hitA.card + (degBound - cutB.card) ≤
          1 + hitA.card * (degBound - cutB.card) := by
        nlinarith only [hHitPos, hMarginPos]
      have hNat : cutAlt.card + 1 + (degBound - cutB.card) ≤
          3 + remB.card + nonSingles.card := by omega
      have hCutBLtDeg : cutB.card ≤ degBound := by omega
      have hQ : (cutAlt.card : ℚ) + 1 + ((degBound : ℚ) - (cutB.card : ℚ)) ≤
          3 + (remB.card : ℚ) + (nonSingles.card : ℚ) := by
        have hCast : ((degBound - cutB.card : ℕ) : ℚ) = (degBound : ℚ) - (cutB.card : ℚ) :=
          Nat.cast_sub hCutBLtDeg
        have hNatQ : (cutAlt.card : ℚ) + 1 + ((degBound - cutB.card : ℕ) : ℚ) ≤
            3 + (remB.card : ℚ) + (nonSingles.card : ℚ) := by exact_mod_cast hNat
        rwa [hCast] at hNatQ
      nlinarith only [hQ, hCutAltSuccGe, hDegRat, hSmallB, hRemBUb, hNonSinglesUb, hLamLt, hNGe]
  · -- Small-`cutA` branch: pack neighborhoods of `remB ∩ highCut` representatives into `remA`.
    have hSmallA : (cutA.card : ℚ) ≤ (19 / 100 + 4 * lam) * nQ - 5 / 2 := by
      linarith only [hCutABSumUb, hSmallB]
    let hitB := otherComps.filter fun comp =>
      (compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ (remB ∩ highCut)).Nonempty
    let missB := otherComps \ hitB
    let usedA : Finset V :=
      hitB.biUnion fun comp => compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remA
    have hUsedAGe : (hitB.card : ℚ) * (dHigh - (cutA.card : ℚ)) ≤ (usedA.card : ℚ) := by
      have hDisjUsed : Set.PairwiseDisjoint (↑hitB)
          (fun comp => compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remA) := by
        intro compX _ compY _ hNe
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (disjoint_compVerts hNe)
      rw [Finset.card_biUnion hDisjUsed, cast_sum_rat]
      calc
        (hitB.card : ℚ) * (dHigh - (cutA.card : ℚ))
            = ∑ _comp ∈ hitB, (dHigh - (cutA.card : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ comp ∈ hitB,
              ((compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remA).card : ℚ) := by
          refine Finset.sum_le_sum fun comp hComp => ?_
          have hCompO : comp ∈ otherComps := (Finset.mem_filter.mp hComp).1
          rcases (Finset.mem_filter.mp hComp).2 with ⟨y, hyMem⟩
          have hyComp := (Finset.mem_inter.mp hyMem).1
          have hyRemB := (Finset.mem_inter.mp (Finset.mem_inter.mp hyMem).2).1
          have hyHigh := (Finset.mem_inter.mp (Finset.mem_inter.mp hyMem).2).2
          have hyCut : y ∈ cut := (Finset.mem_sdiff.mp hyRemB).1
          have hyNeB : y ≠ bHigh := fun hEq =>
            (Finset.mem_sdiff.mp hyRemB).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq))
          have hNbrSub : (G.neighborFinset y ∩ singles) \ cutA ⊆
              compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remA := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwNS, hwNotCA⟩
            have hAdjYW : G.Adj y w := (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hwNS).1
            have hwS : w ∈ singles := (Finset.mem_inter.mp hwNS).2
            have hwNotAlt : w ∉ cutAlt := fun h =>
              hwNotCA (Finset.mem_inter.mpr ⟨h, hwS⟩)
            have hAdjDel : (G.deleteEdges {s(aHigh, bHigh)}).Adj y w := by
              rw [deleteEdges_singleton_adj]
              refine ⟨hAdjYW, ?_⟩
              intro hEq
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨hYA, _⟩ | ⟨hYB, _⟩
              · exact Finset.disjoint_right.mp hDisjSC hyCut (hYA ▸ haHighSingles)
              · exact hyNeB hYB
            have hwComp : w ∈ compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp := by
              rcases mem_compVerts_iff.mp hyComp with ⟨_, hEqY⟩
              refine mem_compVerts_iff.mpr ⟨hwNotAlt, ?_⟩
              rw [← hEqY]
              exact ConnectedComponent.eq.mpr
                (Adj.reachable
                  (G := (G.deleteEdges {s(aHigh, bHigh)}).induce {t : V | t ∉ cutAlt}) hAdjDel.symm)
            have hwInTarget := hOtherSubVerts comp hCompO hwComp
            have hwRemA : w ∈ remA := by
              rcases Finset.mem_union.mp hwInTarget with hAB | hNS
              · rcases Finset.mem_union.mp hAB with hRA | hRB
                · exact hRA
                · exact absurd (Finset.mem_sdiff.mp hRB).1 (Finset.disjoint_left.mp hDisjSC hwS)
              · exact absurd (Finset.mem_sdiff.mp hNS).1 (Finset.disjoint_left.mp hDisjSN hwS)
            exact Finset.mem_inter.mpr ⟨hwComp, hwRemA⟩
          have hDiffNat : (G.neighborFinset y ∩ singles).card ≤
              ((G.neighborFinset y ∩ singles) \ cutA).card + cutA.card := by
            have hSdiff : ((G.neighborFinset y ∩ singles) \ cutA).card =
                (G.neighborFinset y ∩ singles).card - (cutA ∩ (G.neighborFinset y ∩ singles)).card :=
              Finset.card_sdiff
            have hILe : (cutA ∩ (G.neighborFinset y ∩ singles)).card ≤ cutA.card :=
              Finset.card_le_card Finset.inter_subset_left
            omega
          have hCardLe := Finset.card_le_card hNbrSub
          have hQ : ((G.neighborFinset y ∩ singles).card : ℚ) ≤
              ((compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remA).card : ℚ) +
                (cutA.card : ℚ) := by
            exact_mod_cast (by omega : (G.neighborFinset y ∩ singles).card ≤
              (compVerts (G.deleteEdges {s(aHigh, bHigh)}) cutAlt comp ∩ remA).card + cutA.card)
          have hH := hHighDegSingles y hyHigh
          linarith only [hQ, hH]
    have hUsedASub : usedA ⊆ remA := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨_, _, hwM⟩
      exact (Finset.mem_inter.mp hwM).2
    have hMissBLe : missB.card ≤ (remA \ usedA).card + lowCut.card + nonSingles.card := by
      have hHit := card_comps_le_card_of_hit missB ((remA \ usedA) ∪ lowCut ∪ nonSingles)
        fun comp hComp => by
          have hCompO : comp ∈ otherComps := (Finset.mem_sdiff.mp hComp).1
          have hNotHitB : comp ∉ hitB := (Finset.mem_sdiff.mp hComp).2
          rcases compVerts_nonempty comp with ⟨w, hw⟩
          refine ⟨w, Finset.mem_inter.mpr ⟨hw, ?_⟩⟩
          rcases Finset.mem_union.mp (hOtherSubVerts comp hCompO hw) with hAB | hNS
          · rcases Finset.mem_union.mp hAB with hRA | hRB
            · refine Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨hRA, fun hwUsed => ?_⟩))
              rcases Finset.mem_biUnion.mp hwUsed with ⟨comp', hComp', hwM⟩
              have hNe : comp ≠ comp' := fun hEq => hNotHitB (hEq ▸ hComp')
              exact Finset.disjoint_left.mp (disjoint_compVerts hNe) hw
                (Finset.mem_inter.mp hwM).1
            · by_cases hwLow : w ∈ lowCut
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwLow)
              · exfalso
                have hwHigh : w ∈ highCut :=
                  Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hRB).1, hwLow⟩
                exact hNotHitB (Finset.mem_filter.mpr
                  ⟨hCompO, w, Finset.mem_inter.mpr ⟨hw, Finset.mem_inter.mpr ⟨hRB, hwHigh⟩⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hNS).1
      have hUnionOuter := Finset.card_union_le ((remA \ usedA) ∪ lowCut) nonSingles
      have hUnionInner := Finset.card_union_le (remA \ usedA) lowCut
      omega
    have hOtherSplit : hitB.card + missB.card = otherComps.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ otherComps)]
    have hRemADiff : (remA \ usedA).card + usedA.card = remA.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsedASub]
      have hLe := Finset.card_le_card hUsedASub
      omega
    have hTotalQ :
        (cutAlt.card : ℚ) + 1 + (usedA.card : ℚ) ≤
          2 + (hitB.card : ℚ) + (remA.card : ℚ) + (lowCut.card : ℚ) + (nonSingles.card : ℚ) := by
      have hNat : cutAlt.card + 1 + usedA.card ≤
          2 + hitB.card + remA.card + lowCut.card + nonSingles.card := by omega
      exact_mod_cast hNat
    by_cases hHitEmpty : hitB.card = 0
    · have hHitZ : (hitB.card : ℚ) = 0 := by exact_mod_cast hHitEmpty
      have hUsedNonneg : (0 : ℚ) ≤ (usedA.card : ℚ) := Nat.cast_nonneg _
      have hQuadNeg : -(44 / 10 : ℚ) * lam + 80 * lam ^ 2 ≤ 0 := by
        nlinarith only [hLamPos, hLamLt]
      have hLamQuadNeg : (-(44 / 10 : ℚ) * lam + 80 * lam ^ 2) * nQ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hQuadNeg (le_of_lt hNPos)
      nlinarith only [hTotalQ, hHitZ, hUsedNonneg, hCutAltSuccGe, hRemAUb, hLowCardUb,
        hNonSinglesUb, hLamQuadNeg, hNGe]
    · have hHitGeQ : (1 : ℚ) ≤ (hitB.card : ℚ) := by
        have hPos : 1 ≤ hitB.card := by omega
        exact_mod_cast hPos
      have hMarginGe : (1 : ℚ) ≤ dHigh - (cutA.card : ℚ) := by
        dsimp [dHigh]
        nlinarith only [hSmallA, hLamLt, hNGe]
      have hReduce :
          (hitB.card : ℚ) + (dHigh - (cutA.card : ℚ)) ≤
            1 + (hitB.card : ℚ) * (dHigh - (cutA.card : ℚ)) := by
        nlinarith only [hHitGeQ, hMarginGe]
      have hLamQuadUb : ((36 / 10 : ℚ) * lam + 80 * lam ^ 2) * nQ ≤ (34 / 1000 : ℚ) * nQ := by
        have hQ : (36 / 10 : ℚ) * lam + 80 * lam ^ 2 ≤ (34 / 1000 : ℚ) := by
          nlinarith only [hLamPos, hLamLt]
        nlinarith only [hQ, hNPos]
      dsimp [dHigh] at hReduce hUsedAGe
      nlinarith only [hTotalQ, hUsedAGe, hReduce, hCutAltSuccGe, hSmallA, hRemAUb,
        hLowCardUb, hNonSinglesUb, hLamQuadUb, hNGe]

end HighBetaCorner

end KriesellMinimallyTough
