module

public import KriesellMinimallyTough.CutSizeBound
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Edge Counting Bounds for Minimally Unit-Tough Graphs

This module establishes the zero-linear-error edge counting inequalities between a toughness-critical
cut and its complement, proves the universal `n / 3 + 5` degree bound (which settles all graphs on
fewer than 300 vertices), and excludes the central cut-density interval `[43/125, 123/250]` at
slope `33/100` and offset `6`.
-/

set_option autoImplicit false

@[expose] public section

namespace KriesellMinimallyTough

open SimpleGraph

section CountingPrimitives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed adjacency count from `leftSet` to `rightSet` (equals `2 * e(G[S])` when
`leftSet = rightSet = S`, and `e(X, Y)` when `leftSet` and `rightSet` are disjoint). -/
def crossEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (leftSet rightSet : Finset V) : ℕ :=
  ∑ x ∈ leftSet, (G.neighborFinset x ∩ rightSet).card

/-- Directed non-edge count inside `sub`, satisfying
`crossEdgeCount G sub sub + missingEdgeCount G sub = sub.card * (sub.card - 1)`. -/
def missingEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V) : ℕ :=
  ∑ x ∈ sub, (sub.card - 1 - (G.neighborFinset x ∩ sub).card)

lemma crossEdgeCount_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (leftSet rightSet : Finset V) :
    crossEdgeCount G leftSet rightSet = crossEdgeCount G rightSet leftSet := by
  unfold crossEdgeCount
  have hRewrite : ∀ (aSet bSet : Finset V),
      ∑ x ∈ aSet, (G.neighborFinset x ∩ bSet).card =
        ∑ x ∈ aSet, ∑ y ∈ bSet, if G.Adj x y then 1 else 0 := by
    intro aSet bSet
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
  rw [hRewrite leftSet rightSet, hRewrite rightSet leftSet, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hAdj : G.Adj x y
  · simp [hAdj, hAdj.symm]
  · have hSymm : ¬ G.Adj y x := fun h => hAdj h.symm
    simp [hAdj, hSymm]

lemma crossEdgeCount_union_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {leftA leftB rightSet : Finset V} (hDisj : Disjoint leftA leftB) :
    crossEdgeCount G (leftA ∪ leftB) rightSet =
      crossEdgeCount G leftA rightSet + crossEdgeCount G leftB rightSet :=
  Finset.sum_union hDisj

lemma crossEdgeCount_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {leftSet rightA rightB : Finset V} (hDisj : Disjoint rightA rightB) :
    crossEdgeCount G leftSet (rightA ∪ rightB) =
      crossEdgeCount G leftSet rightA + crossEdgeCount G leftSet rightB := by
  rw [crossEdgeCount_comm, crossEdgeCount_union_left G hDisj, crossEdgeCount_comm G rightA,
    crossEdgeCount_comm G rightB]

lemma sum_degree_eq_crossEdgeCount_add (G : SimpleGraph V) [DecidableRel G.Adj]
    {sub part : Finset V} (hDisj : Disjoint sub part)
    (hNbr : ∀ x ∈ sub, G.neighborFinset x ⊆ sub ∪ part) :
    ∑ x ∈ sub, G.degree x = crossEdgeCount G sub sub + crossEdgeCount G sub part := by
  unfold crossEdgeCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← G.card_neighborFinset_eq_degree x]
  have hSplit : G.neighborFinset x = (G.neighborFinset x ∩ sub) ∪ (G.neighborFinset x ∩ part) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hy
      rcases Finset.mem_union.mp (hNbr x hx hy) with hyS | hyP
      · exact Or.inl ⟨hy, hyS⟩
      · exact Or.inr ⟨hy, hyP⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hDisjInter : Disjoint (G.neighborFinset x ∩ sub) (G.neighborFinset x ∩ part) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisj
  conv_lhs => rw [hSplit]
  exact Finset.card_union_of_disjoint hDisjInter

lemma card_inter_self_le_pred (G : SimpleGraph V) [DecidableRel G.Adj]
    {sub : Finset V} {x : V} (hx : x ∈ sub) :
    (G.neighborFinset x ∩ sub).card ≤ sub.card - 1 := by
  have hSub : G.neighborFinset x ∩ sub ⊆ sub.erase x := by
    intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyN, hyS⟩
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp hyN).ne.symm, hyS⟩
  calc
    (G.neighborFinset x ∩ sub).card ≤ (sub.erase x).card := Finset.card_le_card hSub
    _ = sub.card - 1 := Finset.card_erase_of_mem hx

lemma crossEdgeCount_self_add_missing (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V) :
    crossEdgeCount G sub sub + missingEdgeCount G sub = sub.card * (sub.card - 1) := by
  unfold crossEdgeCount missingEdgeCount
  rw [← Finset.sum_add_distrib]
  calc
    ∑ x ∈ sub, ((G.neighborFinset x ∩ sub).card +
        (sub.card - 1 - (G.neighborFinset x ∩ sub).card))
        = ∑ _x ∈ sub, (sub.card - 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hLe := card_inter_self_le_pred G hx
          omega
    _ = sub.card * (sub.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma crossEdgeCount_self_le (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V) :
    crossEdgeCount G sub sub ≤ sub.card * (sub.card - 1) := by
  have hEq := crossEdgeCount_self_add_missing G sub
  omega

lemma crossEdgeCount_biUnion_compVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : Finset V)
    (subComps : Finset (G.induce {v : V | v ∉ cut}).ConnectedComponent) :
    crossEdgeCount G (subComps.biUnion (compVerts G cut)) (subComps.biUnion (compVerts G cut)) =
      ∑ comp ∈ subComps, crossEdgeCount G (compVerts G cut comp) (compVerts G cut comp) := by
  unfold crossEdgeCount
  have hDisj : Set.PairwiseDisjoint (↑subComps) (compVerts G cut) := by
    intro compA _ compB _ hne
    exact disjoint_compVerts hne
  rw [Finset.sum_biUnion hDisj]
  refine Finset.sum_congr rfl fun comp hComp => Finset.sum_congr rfl fun x hx => ?_
  congr 1
  ext y
  simp only [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hyN, compY, _, hyCompY⟩
    have hEqComp := comp_eq_of_adj_mem_compVerts hx hyCompY ((G.mem_neighborFinset x y).mp hyN)
    exact ⟨hyN, hEqComp ▸ hyCompY⟩
  · rintro ⟨hyN, hyComp⟩
    exact ⟨hyN, comp, hComp, hyComp⟩

omit [Fintype V] [DecidableEq V] in
lemma cast_sum_rat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℚ) = ∑ i ∈ s, (f i : ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

omit [Fintype V] [DecidableEq V] in
lemma sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      omega

lemma sum_compVerts_excess (G : SimpleGraph V) (cut : Finset V)
    [Fintype (G.induce {v : V | v ∉ cut}).ConnectedComponent] :
    ∑ comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent,
        ((compVerts G cut comp).card - 1) + compCount G cut + cut.card = Fintype.card V := by
  have hSum := sum_card_compVerts G cut
  have hCutLe : cut.card ≤ Fintype.card V := Finset.card_le_univ cut
  have hSplit :
      ∑ comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent,
          ((compVerts G cut comp).card - 1) +
        Fintype.card (G.induce {v : V | v ∉ cut}).ConnectedComponent =
      ∑ comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent, (compVerts G cut comp).card := by
    have hUnits :
        Fintype.card (G.induce {v : V | v ∉ cut}).ConnectedComponent =
          ∑ _comp : (G.induce {v : V | v ∉ cut}).ConnectedComponent, 1 := by simp
    rw [hUnits, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun comp _ => ?_
    have hPos := card_compVerts_pos comp
    omega
  rw [compCount_eq_fintype_card]
  omega

end CountingPrimitives

section RationalPolynomials

/-- Lower bound polynomial `L(beta) = (1 - beta) * slope - (1 - 2 * beta)^2` for `e(A, B) / n^2`. -/
def lowerPoly (slope beta : ℚ) : ℚ :=
  (1 - beta) * slope - (1 - 2 * beta) ^ 2

/-- Upper bound polynomial on `(slope, splitBeta slope]`. -/
def upperLeftPoly (slope beta : ℚ) : ℚ :=
  slope * (1 - 2 * slope) + (beta - slope) * (3 / 2 - 3 * beta)

/-- Upper bound polynomial on `[splitBeta slope, 1 / 2)`. -/
def upperRightPoly (slope beta : ℚ) : ℚ :=
  beta * (1 - 2 * slope)

/-- Transition point where the two degree upper bounds agree. -/
def splitBeta (slope : ℚ) : ℚ :=
  1 / 6 + 2 / 3 * slope

end RationalPolynomials

section CutCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Summary of the zero-linear-error KSV counting inequalities for a critical cut `cut`. -/
structure CutCountingBounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : Finset V) (slope : ℚ) : Prop where
  card_ge_nine : 9 ≤ Fintype.card V
  beta_gt_slope : slope < (cut.card : ℚ) / (Fintype.card V : ℚ)
  beta_lt_half : (cut.card : ℚ) / (Fintype.card V : ℚ) < 1 / 2
  deg_into_outside_le_of_ge_split :
    splitBeta slope ≤ (cut.card : ℚ) / (Fintype.card V : ℚ) →
      ∀ b ∈ cut,
        ((G.neighborFinset b ∩ (Finset.univ \ cut)).card : ℚ) ≤
          (1 - 2 * slope) * (Fintype.card V : ℚ)
  lower_le_cross :
    lowerPoly slope ((cut.card : ℚ) / (Fintype.card V : ℚ)) * (Fintype.card V : ℚ) ^ 2 ≤
      (crossEdgeCount G (Finset.univ \ cut) cut : ℚ)
  cross_le_upper_left :
    (cut.card : ℚ) / (Fintype.card V : ℚ) ≤ splitBeta slope →
      (crossEdgeCount G (Finset.univ \ cut) cut : ℚ) ≤
        upperLeftPoly slope ((cut.card : ℚ) / (Fintype.card V : ℚ)) * (Fintype.card V : ℚ) ^ 2
  cross_le_upper_right :
    splitBeta slope ≤ (cut.card : ℚ) / (Fintype.card V : ℚ) →
      (crossEdgeCount G (Finset.univ \ cut) cut : ℚ) ≤
        upperRightPoly slope ((cut.card : ℚ) / (Fintype.card V : ℚ)) * (Fintype.card V : ℚ) ^ 2

/-- **Exact KSV Counting Inequalities:** For `slope ∈ [33/100, 1/3]`, `offset ≥ 5`, and a minimally
unit-tough graph with `degBound ≥ slope * n + offset`, every toughness-critical cut satisfies the
exact rational lower and upper edge-count bounds with zero `O(n)` slack. -/
theorem cut_counting_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {degBound : ℕ} {u v : V} {cut : Finset V} {slope offset : ℚ}
    (hMin : IsMinimallyUnitTough G)
    (hDeg : ∀ w : V, degBound ≤ G.degree w)
    (hSlopeLo : (33 / 100 : ℚ) ≤ slope)
    (_hSlopeHi : slope ≤ (1 / 3 : ℚ))
    (hOffset : (5 : ℚ) ≤ offset)
    (hDegRat : slope * (Fintype.card V : ℚ) + offset ≤ (degBound : ℚ))
    (hAdj : G.Adj u v)
    (hCrit : IsCriticalCut G u v cut) :
    CutCountingBounds G cut slope := by
  classical
  have hCardPos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hCardPosQ : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hCardPos
  have hLargeDeg : Fintype.card V + 20 < 4 * degBound := by
    have hQ : (Fintype.card V : ℚ) + 20 < 4 * (degBound : ℚ) := by
      nlinarith only [hSlopeLo, hOffset, hDegRat, hCardPosQ]
    exact_mod_cast hQ
  have hDegLtCard : degBound < Fintype.card V :=
    lt_of_le_of_lt (hDeg u) (G.degree_lt_card_verts u)
  have hCardGeNine : 9 ≤ Fintype.card V := by omega
  have hDegGeEight : 8 ≤ degBound := by omega
  have hCutGe : degBound ≤ cut.card + 2 :=
    critical_cut_ge_deg_sub_pair hMin hDeg hLargeDeg hAdj hCrit
  set nQ : ℚ := (Fintype.card V : ℚ)
  set beta : ℚ := (cut.card : ℚ) / nQ
  have hCutEqBeta : (cut.card : ℚ) = beta * nQ := by
    dsimp [beta]
    field_simp [ne_of_gt hCardPosQ]
  have hBetaLtHalf : beta < 1 / 2 := by
    have hHalfNat : 2 * cut.card + 1 ≤ Fintype.card V := card_le_of_critical_cut hCrit
    have hHalfQ : 2 * (cut.card : ℚ) + 1 ≤ nQ := by
      dsimp [nQ]
      exact_mod_cast hHalfNat
    nlinarith only [hHalfQ, hCutEqBeta, hCardPosQ]
  -- Partition components of `G - cut` into those of size at most 2 and those of size at least 3.
  let smallComps : Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
    Finset.univ.filter fun comp => (compVerts G cut comp).card ≤ 2
  let bigComps : Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent :=
    Finset.univ.filter fun comp => 2 < (compVerts G cut comp).card
  let smallUnion : Finset V := smallComps.biUnion (compVerts G cut)
  let outSet : Finset V := Finset.univ \ cut
  have hSmallUnionSub : smallUnion ⊆ outSet := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨comp, _, hwC⟩
    exact compVerts_subset_sdiff comp hwC
  have hExcessSum :
      ∑ comp : (G.induce {w : V | w ∉ cut}).ConnectedComponent,
          ((compVerts G cut comp).card - 1) + 2 * cut.card = Fintype.card V := by
    have hE := sum_compVerts_excess G cut
    rw [hCrit.comp_eq] at hE
    omega
  have hBigBound : 2 * bigComps.card ≤ Fintype.card V - 2 * cut.card := by
    have hLe :
        ∑ comp ∈ bigComps, 2 ≤
          ∑ comp : (G.induce {w : V | w ∉ cut}).ConnectedComponent,
            ((compVerts G cut comp).card - 1) := by
      calc
        ∑ comp ∈ bigComps, 2
            ≤ ∑ comp ∈ bigComps, ((compVerts G cut comp).card - 1) := by
              refine Finset.sum_le_sum fun comp hComp => ?_
              have hGt : 2 < (compVerts G cut comp).card := (Finset.mem_filter.mp hComp).2
              omega
        _ ≤ ∑ comp : (G.induce {w : V | w ∉ cut}).ConnectedComponent,
              ((compVerts G cut comp).card - 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hLe
    omega
  have hCompCountSplit : smallComps.card + bigComps.card = cut.card := by
    have hDisj : Disjoint smallComps bigComps := by
      rw [Finset.disjoint_left]
      intro comp hS hB
      have hLeS := (Finset.mem_filter.mp hS).2
      have hGtB := (Finset.mem_filter.mp hB).2
      omega
    have hUnion : smallComps ∪ bigComps = Finset.univ := by
      ext comp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        smallComps, bigComps]
      exact le_or_gt (compVerts G cut comp).card 2
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ,
      ← compCount_eq_fintype_card, hCrit.comp_eq]
  have hSmallCompsGe : (2 * beta - 1 / 2) * nQ ≤ (smallComps.card : ℚ) := by
    have hHalfNat : 2 * cut.card + 1 ≤ Fintype.card V := card_le_of_critical_cut hCrit
    have hNat : 4 * cut.card ≤ Fintype.card V + 2 * smallComps.card := by omega
    have hQ : 4 * (cut.card : ℚ) ≤ nQ + 2 * (smallComps.card : ℚ) := by
      dsimp [nQ]
      exact_mod_cast hNat
    linarith only [hQ, hCutEqBeta]
  have hSmallUnionGeComps : smallComps.card ≤ smallUnion.card := by
    have hDisj : Set.PairwiseDisjoint (↑smallComps) (compVerts G cut) := by
      intro compA _ compB _ hne
      exact disjoint_compVerts hne
    rw [Finset.card_biUnion hDisj]
    calc
      smallComps.card = ∑ _comp ∈ smallComps, 1 := by simp
      _ ≤ ∑ comp ∈ smallComps, (compVerts G cut comp).card :=
          Finset.sum_le_sum fun comp _ => card_compVerts_pos comp
  have hSmallUnionGe : (2 * beta - 1 / 2) * nQ ≤ (smallUnion.card : ℚ) := by
    have hQ : (smallComps.card : ℚ) ≤ (smallUnion.card : ℚ) := by exact_mod_cast hSmallUnionGeComps
    linarith only [hSmallCompsGe, hQ]
  -- Every vertex in `smallUnion` has at most 1 neighbor outside `cut`, hence `≥ degBound - 1`
  -- neighbors inside `cut`.
  have hSmallVertDegCut : ∀ a ∈ smallUnion, degBound ≤ (G.neighborFinset a ∩ cut).card + 1 := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨comp, hComp, haC⟩
    have hCompLe : (compVerts G cut comp).card ≤ 2 := (Finset.mem_filter.mp hComp).2
    have hSub : G.neighborFinset a ⊆ (compVerts G cut comp).erase a ∪ (G.neighborFinset a ∩ cut) := by
      intro w hw
      have hMem := neighborFinset_subset_compVerts_union_cut haC hw
      rcases Finset.mem_union.mp hMem with hwC | hwCut
      · exact Finset.mem_union_left _ hwC
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwCut⟩)
    have hDegA := hDeg a
    rw [← G.card_neighborFinset_eq_degree a] at hDegA
    have hCardLe :
        (G.neighborFinset a).card ≤
          ((compVerts G cut comp).erase a).card + (G.neighborFinset a ∩ cut).card :=
      (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem haC] at hCardLe
    omega
  -- Partition `cut` into `nearCut` (adjacent to `smallUnion`) and `farCut` (`cut \ nearCut`).
  let nearCut : Finset V := cut.filter fun b => (G.neighborFinset b ∩ smallUnion).Nonempty
  let farCut : Finset V := cut \ nearCut
  have hNearGtSlope : slope * nQ < (nearCut.card : ℚ) := by
    have hBetaGtQuarter : (1 / 4 : ℚ) < beta := by
      have hCutQ : (degBound : ℚ) ≤ (cut.card : ℚ) + 2 := by exact_mod_cast hCutGe
      nlinarith only [hCutQ, hDegRat, hSlopeLo, hOffset, hCutEqBeta, hCardPosQ]
    have hSmallPos : (0 : ℚ) < (smallUnion.card : ℚ) := by
      nlinarith only [hBetaGtQuarter, hSmallUnionGe, hCardPosQ]
    have hSmallNe : smallUnion.Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast hSmallPos
    rcases hSmallNe with ⟨aSmall, haSmall⟩
    have hNbrSubNear : G.neighborFinset aSmall ∩ cut ⊆ nearCut := by
      intro b hb
      rcases Finset.mem_inter.mp hb with ⟨hbN, hbCut⟩
      refine Finset.mem_filter.mpr ⟨hbCut, aSmall, Finset.mem_inter.mpr ⟨?_, haSmall⟩⟩
      exact (G.mem_neighborFinset b aSmall).mpr ((G.mem_neighborFinset aSmall b).mp hbN).symm
    have hNearGe : degBound ≤ nearCut.card + 1 := by
      have hD := hSmallVertDegCut aSmall haSmall
      have hC := Finset.card_le_card hNbrSubNear
      omega
    have hNearGeQ : (degBound : ℚ) ≤ (nearCut.card : ℚ) + 1 := by exact_mod_cast hNearGe
    linarith only [hNearGeQ, hDegRat, hOffset]
  have hBetaGtSlope : slope < beta := by
    have hNearLeCut : (nearCut.card : ℚ) ≤ (cut.card : ℚ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ cut)
    nlinarith only [hNearGtSlope, hNearLeCut, hCutEqBeta, hCardPosQ]
  -- Degree bound into `outSet` for `b ∈ nearCut`.
  have hDegNear : ∀ b ∈ nearCut,
      ((G.neighborFinset b ∩ outSet).card : ℚ) ≤ (1 - 2 * slope) * nQ := by
    intro b hb
    have hbCut : b ∈ cut := (Finset.mem_filter.mp hb).1
    rcases (Finset.mem_filter.mp hb).2 with ⟨a, haMem⟩
    have hAdjBA : G.Adj b a := (G.mem_neighborFinset b a).mp (Finset.mem_inter.mp haMem).1
    have haSmall : a ∈ smallUnion := (Finset.mem_inter.mp haMem).2
    have haOut : a ∈ outSet := hSmallUnionSub haSmall
    have hAdjAB : G.Adj a b := hAdjBA.symm
    obtain ⟨cutAB, hCritAB⟩ := exists_critical_cut (by omega) hMin hAdjAB
    have hCutABGe : degBound ≤ cutAB.card + 2 :=
      critical_cut_ge_deg_sub_pair hMin hDeg hLargeDeg hAdjAB hCritAB
    have hOpenBound := card_union_neighbors_le_of_critical_cut hCritAB
    let nbrA : Finset V := (G.neighborFinset a ∩ cut).erase b
    let nbrB : Finset V := (G.neighborFinset b ∩ outSet).erase a
    have hDisjAB : Disjoint nbrA nbrB := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      have hwCut : w ∈ cut := (Finset.mem_inter.mp (Finset.mem_erase.mp hwA).2).2
      have hwNotCut : w ∉ cut := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hwB).2).2).2
      exact hwNotCut hwCut
    have hSubOpen : nbrA ∪ nbrB ⊆ (G.neighborFinset a ∪ G.neighborFinset b) \ {a, b} := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwA | hwB
      · have hwb : w ≠ b := (Finset.mem_erase.mp hwA).1
        have hwNA : w ∈ G.neighborFinset a := (Finset.mem_inter.mp (Finset.mem_erase.mp hwA).2).1
        have hwa : w ≠ a := ((G.mem_neighborFinset a w).mp hwNA).ne.symm
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hwNA, by simp [hwa, hwb]⟩
      · have hwa : w ≠ a := (Finset.mem_erase.mp hwB).1
        have hwNB : w ∈ G.neighborFinset b := (Finset.mem_inter.mp (Finset.mem_erase.mp hwB).2).1
        have hwb : w ≠ b := ((G.mem_neighborFinset b w).mp hwNB).ne.symm
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hwNB, by simp [hwa, hwb]⟩
    have hbInA : b ∈ G.neighborFinset a ∩ cut :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hAdjAB, hbCut⟩
    have haInB : a ∈ G.neighborFinset b ∩ outSet :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hAdjBA, haOut⟩
    have hNbrACard : degBound ≤ nbrA.card + 2 := by
      have hD := hSmallVertDegCut a haSmall
      have hE : nbrA.card = (G.neighborFinset a ∩ cut).card - 1 := Finset.card_erase_of_mem hbInA
      omega
    have hNbrBCard : nbrB.card + 1 = (G.neighborFinset b ∩ outSet).card := by
      have hE : nbrB.card = (G.neighborFinset b ∩ outSet).card - 1 := Finset.card_erase_of_mem haInB
      have hPos : 1 ≤ (G.neighborFinset b ∩ outSet).card := Finset.card_pos.mpr ⟨a, haInB⟩
      omega
    have hCardUnion : nbrA.card + nbrB.card ≤
        ((G.neighborFinset a ∪ G.neighborFinset b) \ {a, b}).card := by
      rw [← Finset.card_union_of_disjoint hDisjAB]
      exact Finset.card_le_card hSubOpen
    have hDegBNat : (G.neighborFinset b ∩ outSet).card + 2 * degBound ≤ Fintype.card V + 4 := by
      omega
    have hDegBQ : ((G.neighborFinset b ∩ outSet).card : ℚ) + 2 * (degBound : ℚ) ≤ nQ + 4 := by
      dsimp [nQ]
      exact_mod_cast hDegBNat
    linarith only [hDegBQ, hDegRat, hOffset]
  -- Degree bound into `outSet` for `b ∈ farCut`.
  have hDegFar : ∀ b ∈ farCut,
      ((G.neighborFinset b ∩ outSet).card : ℚ) ≤ (3 / 2 - 3 * beta) * nQ := by
    intro b hb
    have hbCut : b ∈ cut := (Finset.mem_sdiff.mp hb).1
    have hbNotNear : b ∉ nearCut := (Finset.mem_sdiff.mp hb).2
    have hDisjSmall : Disjoint (G.neighborFinset b) smallUnion := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hNe
      have hNonempty := Finset.nonempty_iff_ne_empty.mpr hNe
      exact hbNotNear (Finset.mem_filter.mpr ⟨hbCut, hNonempty⟩)
    have hSub : G.neighborFinset b ∩ outSet ⊆ outSet \ smallUnion := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwO⟩
      exact Finset.mem_sdiff.mpr ⟨hwO, Finset.disjoint_left.mp hDisjSmall hwN⟩
    have hCardLe : (G.neighborFinset b ∩ outSet).card + smallUnion.card ≤ outSet.card := by
      have hLe := Finset.card_le_card hSub
      have hSdiff : (outSet \ smallUnion).card = outSet.card - smallUnion.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSmallUnionSub]
      have hSubCard := Finset.card_le_card hSmallUnionSub
      omega
    have hOutCard : outSet.card + cut.card = Fintype.card V := by
      dsimp [outSet]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hCutLe := Finset.card_le_univ cut
      omega
    have hQ : ((G.neighborFinset b ∩ outSet).card : ℚ) + (smallUnion.card : ℚ) + (cut.card : ℚ) ≤
        nQ := by
      dsimp [nQ]
      exact_mod_cast (by omega : (G.neighborFinset b ∩ outSet).card + smallUnion.card + cut.card ≤
        Fintype.card V)
    linarith only [hQ, hSmallUnionGe, hCutEqBeta]
  -- Assemble upper bounds on `crossEdgeCount G outSet cut`.
  have hCutSplit : nearCut ∪ farCut = cut :=
    Finset.union_sdiff_of_subset (Finset.filter_subset _ cut)
  have hDisjCutSplit : Disjoint nearCut farCut := Finset.disjoint_sdiff
  have hNearFarCard : (nearCut.card : ℚ) + (farCut.card : ℚ) = beta * nQ := by
    have hNat : nearCut.card + farCut.card = cut.card := by
      rw [← Finset.card_union_of_disjoint hDisjCutSplit, hCutSplit]
    have hQ : (nearCut.card : ℚ) + (farCut.card : ℚ) = (cut.card : ℚ) := by exact_mod_cast hNat
    linarith only [hQ, hCutEqBeta]
  have hCrossSplit :
      (crossEdgeCount G outSet cut : ℚ) ≤
        (nearCut.card : ℚ) * ((1 - 2 * slope) * nQ) +
          (farCut.card : ℚ) * ((3 / 2 - 3 * beta) * nQ) := by
    rw [crossEdgeCount_comm, ← hCutSplit, crossEdgeCount_union_left G hDisjCutSplit]
    push_cast
    have hSumNear : (crossEdgeCount G nearCut outSet : ℚ) ≤
        (nearCut.card : ℚ) * ((1 - 2 * slope) * nQ) := by
      unfold crossEdgeCount
      rw [cast_sum_rat]
      calc
        ∑ b ∈ nearCut, ((G.neighborFinset b ∩ outSet).card : ℚ)
            ≤ ∑ _b ∈ nearCut, ((1 - 2 * slope) * nQ) :=
              Finset.sum_le_sum fun b hb => hDegNear b hb
        _ = (nearCut.card : ℚ) * ((1 - 2 * slope) * nQ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hSumFar : (crossEdgeCount G farCut outSet : ℚ) ≤
        (farCut.card : ℚ) * ((3 / 2 - 3 * beta) * nQ) := by
      unfold crossEdgeCount
      rw [cast_sum_rat]
      calc
        ∑ b ∈ farCut, ((G.neighborFinset b ∩ outSet).card : ℚ)
            ≤ ∑ _b ∈ farCut, ((3 / 2 - 3 * beta) * nQ) :=
              Finset.sum_le_sum fun b hb => hDegFar b hb
        _ = (farCut.card : ℚ) * ((3 / 2 - 3 * beta) * nQ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hSumNear, hSumFar]
  have hDegAllOfGeSplit :
      splitBeta slope ≤ beta →
        ∀ b ∈ cut, ((G.neighborFinset b ∩ outSet).card : ℚ) ≤ (1 - 2 * slope) * nQ := by
    intro hGe b hb
    by_cases hbNear : b ∈ nearCut
    · exact hDegNear b hbNear
    · have hbFar : b ∈ farCut := Finset.mem_sdiff.mpr ⟨hb, hbNear⟩
      have hFar := hDegFar b hbFar
      have hComp : (3 / 2 - 3 * beta) * nQ ≤ (1 - 2 * slope) * nQ := by
        unfold splitBeta at hGe
        nlinarith only [hGe, hCardPosQ]
      linarith only [hFar, hComp]
  have hUpperLeft :
      beta ≤ splitBeta slope →
        (crossEdgeCount G outSet cut : ℚ) ≤ upperLeftPoly slope beta * nQ ^ 2 := by
    intro hLe
    unfold splitBeta at hLe
    unfold upperLeftPoly
    have hSlack : (0 : ℚ) ≤ ((nearCut.card : ℚ) - slope * nQ) *
        ((3 / 2 - 3 * beta) - (1 - 2 * slope)) :=
      mul_nonneg (by linarith only [hNearGtSlope]) (by linarith only [hLe])
    have hSlackN : (0 : ℚ) ≤
        ((nearCut.card : ℚ) - slope * nQ) * ((3 / 2 - 3 * beta) - (1 - 2 * slope)) * nQ :=
      mul_nonneg hSlack (le_of_lt hCardPosQ)
    have hFarEq : (farCut.card : ℚ) = beta * nQ - (nearCut.card : ℚ) := by
      linarith only [hNearFarCard]
    have hId :
        (slope * (1 - 2 * slope) + (beta - slope) * (3 / 2 - 3 * beta)) * nQ ^ 2 -
          ((nearCut.card : ℚ) * ((1 - 2 * slope) * nQ) +
            (farCut.card : ℚ) * ((3 / 2 - 3 * beta) * nQ)) =
        ((nearCut.card : ℚ) - slope * nQ) * ((3 / 2 - 3 * beta) - (1 - 2 * slope)) * nQ := by
      rw [hFarEq]
      ring
    linarith only [hCrossSplit, hId, hSlackN]
  have hUpperRight :
      splitBeta slope ≤ beta →
        (crossEdgeCount G outSet cut : ℚ) ≤ upperRightPoly slope beta * nQ ^ 2 := by
    intro hGe
    unfold splitBeta at hGe
    unfold upperRightPoly
    have hNonnegFar : (0 : ℚ) ≤ (farCut.card : ℚ) := Nat.cast_nonneg _
    have hSlack : (0 : ℚ) ≤ (farCut.card : ℚ) * ((1 - 2 * slope) - (3 / 2 - 3 * beta)) :=
      mul_nonneg hNonnegFar (by linarith only [hGe])
    have hSlackN : (0 : ℚ) ≤ (farCut.card : ℚ) * ((1 - 2 * slope) - (3 / 2 - 3 * beta)) * nQ :=
      mul_nonneg hSlack (le_of_lt hCardPosQ)
    have hNearEq : (nearCut.card : ℚ) = beta * nQ - (farCut.card : ℚ) := by
      linarith only [hNearFarCard]
    have hId :
        beta * (1 - 2 * slope) * nQ ^ 2 -
          ((nearCut.card : ℚ) * ((1 - 2 * slope) * nQ) +
            (farCut.card : ℚ) * ((3 / 2 - 3 * beta) * nQ)) =
        (farCut.card : ℚ) * ((1 - 2 * slope) - (3 / 2 - 3 * beta)) * nQ := by
      rw [hNearEq]
      ring
    linarith only [hCrossSplit, hId, hSlackN]
  -- Lower bound on `crossEdgeCount G outSet cut`.
  have hLower : lowerPoly slope beta * nQ ^ 2 ≤ (crossEdgeCount G outSet cut : ℚ) := by
    have hOutCard : outSet.card + cut.card = Fintype.card V := by
      dsimp [outSet]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hCutLe := Finset.card_le_univ cut
      omega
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
    have hSelfUb :
        crossEdgeCount G outSet outSet ≤
          (Fintype.card V - 2 * cut.card) ^ 2 + (Fintype.card V - 2 * cut.card) := by
      have hEqOut : (Finset.univ :
          Finset (G.induce {w : V | w ∉ cut}).ConnectedComponent).biUnion (compVerts G cut) =
          outSet := biUnion_compVerts G cut
      rw [← hEqOut, crossEdgeCount_biUnion_compVerts G cut]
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
          have hSub : (compVerts G cut comp).card = ((compVerts G cut comp).card - 1) + 1 := by
            omega
          conv_lhs => rw [hSub]
          rw [add_mul, one_mul, sq, Nat.add_sub_cancel]
        omega
      calc
        ∑ comp, crossEdgeCount G (compVerts G cut comp) (compVerts G cut comp)
            ≤ ∑ comp, ((ex comp) ^ 2 + ex comp) := Finset.sum_le_sum fun comp _ => hTerm comp
        _ = (∑ comp, (ex comp) ^ 2) + ∑ comp, ex comp := Finset.sum_add_distrib
        _ ≤ (∑ comp, ex comp) ^ 2 + ∑ comp, ex comp := by
              have hSq := sum_sq_le_sq_sum Finset.univ ex
              omega
        _ = (Fintype.card V - 2 * cut.card) ^ 2 + (Fintype.card V - 2 * cut.card) := by
              have hExEq : ∑ comp, ex comp = Fintype.card V - 2 * cut.card := by
                dsimp [ex]
                omega
              rw [hExEq]
    have hHalfNat : 2 * cut.card + 1 ≤ Fintype.card V := card_le_of_critical_cut hCrit
    have hOutQ : (outSet.card : ℚ) = (1 - beta) * nQ := by
      have hQ : (outSet.card : ℚ) + (cut.card : ℚ) = nQ := by
        dsimp [nQ]
        exact_mod_cast hOutCard
      linarith only [hQ, hCutEqBeta]
    have hRemQ : ((Fintype.card V - 2 * cut.card : ℕ) : ℚ) = (1 - 2 * beta) * nQ := by
      have hQ : ((Fintype.card V - 2 * cut.card : ℕ) : ℚ) + 2 * (cut.card : ℚ) = nQ := by
        dsimp [nQ]
        exact_mod_cast (by omega : Fintype.card V - 2 * cut.card + 2 * cut.card = Fintype.card V)
      linarith only [hQ, hCutEqBeta]
    have hCrossGeQ :
        (outSet.card : ℚ) * (degBound : ℚ) ≤
          ((Fintype.card V - 2 * cut.card : ℕ) : ℚ) ^ 2 +
            ((Fintype.card V - 2 * cut.card : ℕ) : ℚ) +
            (crossEdgeCount G outSet cut : ℚ) := by
      have hNat :
          outSet.card * degBound ≤
            (Fintype.card V - 2 * cut.card) ^ 2 + (Fintype.card V - 2 * cut.card) +
              crossEdgeCount G outSet cut := by omega
      exact_mod_cast hNat
    rw [hOutQ, hRemQ] at hCrossGeQ
    unfold lowerPoly
    have hRemPos : (0 : ℚ) ≤ (1 - beta) * nQ := by
      nlinarith only [hBetaLtHalf, hCardPosQ]
    have hDegMul : (1 - beta) * nQ * (slope * nQ + offset) ≤ (1 - beta) * nQ * (degBound : ℚ) :=
      mul_le_mul_of_nonneg_left hDegRat hRemPos
    have hOffSlack : (0 : ℚ) ≤ (1 - beta) * (offset - 5) :=
      mul_nonneg (by linarith only [hBetaLtHalf]) (by linarith only [hOffset])
    have hLinPos : (0 : ℚ) ≤ ((1 - beta) * offset - (1 - 2 * beta)) * nQ := by
      nlinarith only [hOffSlack, hBetaLtHalf, hCardPosQ]
    nlinarith only [hCrossGeQ, hDegMul, hLinPos]
  exact ⟨hCardGeNine, hBetaGtSlope, hBetaLtHalf, hDegAllOfGeSplit, hLower, hUpperLeft, hUpperRight⟩

/-- **Universal `n / 3 + 5` Bound:** Every minimally unit-tough finite simple graph on a nonempty
vertex set satisfies `3 * degBound < Fintype.card V + 15`. In particular, for `Fintype.card V ≤ 299`,
this immediately implies `100 * degBound < 33 * Fintype.card V + 600`. -/
theorem minimally_unit_tough_triple_deg_bound [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {degBound : ℕ}
    (hMin : IsMinimallyUnitTough G)
    (hDeg : ∀ w : V, degBound ≤ G.degree w) :
    3 * degBound < Fintype.card V + 15 := by
  by_contra hNot
  push Not at hNot
  obtain ⟨u⟩ := ‹Nonempty V›
  have hDegLtCard : degBound < Fintype.card V :=
    lt_of_le_of_lt (hDeg u) (G.degree_lt_card_verts u)
  have hCardGeNine : 9 ≤ Fintype.card V := by omega
  have hNbrNe : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree u]
    have hDu := hDeg u
    omega
  rcases hNbrNe with ⟨v, hv⟩
  have hAdj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  obtain ⟨cut, hCrit⟩ := exists_critical_cut (by omega) hMin hAdj
  have hDegRat : (1 / 3 : ℚ) * (Fintype.card V : ℚ) + 5 ≤ (degBound : ℚ) := by
    have hQ : (Fintype.card V : ℚ) + 15 ≤ 3 * (degBound : ℚ) := by exact_mod_cast hNot
    linarith
  have hBounds := cut_counting_bounds hMin hDeg (by norm_num) le_rfl le_rfl hDegRat hAdj hCrit
  set nQ : ℚ := (Fintype.card V : ℚ)
  set beta : ℚ := (cut.card : ℚ) / nQ
  have hNPos : (0 : ℚ) < nQ := by
    dsimp [nQ]
    have hPos : 0 < Fintype.card V := by omega
    exact_mod_cast hPos
  have hBetaLo : (1 / 3 : ℚ) < beta := hBounds.beta_gt_slope
  have hBetaHi : beta < (1 / 2 : ℚ) := hBounds.beta_lt_half
  have hLow := hBounds.lower_le_cross
  by_cases hSplit : beta ≤ splitBeta (1 / 3 : ℚ)
  · have hUp := hBounds.cross_le_upper_left hSplit
    have hPoly : lowerPoly (1 / 3 : ℚ) beta ≤ upperLeftPoly (1 / 3 : ℚ) beta := by
      have hSqPos : (0 : ℚ) < nQ ^ 2 := by positivity
      nlinarith only [hLow, hUp, hSqPos]
    unfold splitBeta at hSplit
    unfold lowerPoly upperLeftPoly at hPoly
    nlinarith only [hPoly, hBetaLo, hSplit]
  · have hGe : splitBeta (1 / 3 : ℚ) ≤ beta := le_of_not_ge hSplit
    have hUp := hBounds.cross_le_upper_right hGe
    have hPoly : lowerPoly (1 / 3 : ℚ) beta ≤ upperRightPoly (1 / 3 : ℚ) beta := by
      have hSqPos : (0 : ℚ) < nQ ^ 2 := by positivity
      nlinarith only [hLow, hUp, hSqPos]
    unfold lowerPoly upperRightPoly at hPoly
    nlinarith only [hPoly, hBetaLo, hBetaHi]

/-- **Central Cut-Density Exclusion:** At slope `33/100` and offset `6`, no critical cut can have
normalized size `beta ∈ [43/125, 123/250]`. -/
theorem not_beta_in_central_interval {G : SimpleGraph V} [DecidableRel G.Adj]
    {cut : Finset V}
    (hBounds : CutCountingBounds G cut (33 / 100 : ℚ)) :
    ¬ ((43 / 125 : ℚ) ≤ (cut.card : ℚ) / (Fintype.card V : ℚ) ∧
        (cut.card : ℚ) / (Fintype.card V : ℚ) ≤ (123 / 250 : ℚ)) := by
  rintro ⟨hLo, hHi⟩
  set nQ : ℚ := (Fintype.card V : ℚ)
  set beta : ℚ := (cut.card : ℚ) / nQ
  have hNPos : (0 : ℚ) < nQ := by
    dsimp [nQ]
    have hPos : 0 < Fintype.card V := lt_of_lt_of_le (by omega) hBounds.card_ge_nine
    exact_mod_cast hPos
  have hSqPos : (0 : ℚ) < nQ ^ 2 := by positivity
  have hLow := hBounds.lower_le_cross
  by_cases hSplit : beta ≤ splitBeta (33 / 100 : ℚ)
  · have hUp := hBounds.cross_le_upper_left hSplit
    have hPoly : lowerPoly (33 / 100 : ℚ) beta ≤ upperLeftPoly (33 / 100 : ℚ) beta := by
      nlinarith only [hLow, hUp, hSqPos]
    unfold splitBeta at hSplit
    unfold lowerPoly upperLeftPoly at hPoly
    -- `D_left(beta) = -beta^2 + 59/50 * beta - 359/1250 > 0` on `[43/125, 29/75]`.
    have hProd : (0 : ℚ) ≤ (beta - 43 / 125) * (29 / 75 - beta) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hPoly, hLo, hSplit, hProd]
  · have hGe : splitBeta (33 / 100 : ℚ) ≤ beta := le_of_not_ge hSplit
    have hUp := hBounds.cross_le_upper_right hGe
    have hPoly : lowerPoly (33 / 100 : ℚ) beta ≤ upperRightPoly (33 / 100 : ℚ) beta := by
      nlinarith only [hLow, hUp, hSqPos]
    unfold splitBeta at hGe
    unfold lowerPoly upperRightPoly at hPoly
    -- `D_right(beta) = -4 * beta^2 + 333/100 * beta - 67/100 > 0` on `[29/75, 123/250]`.
    have hProd : (0 : ℚ) ≤ (beta - 29 / 75) * (123 / 250 - beta) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hPoly, hGe, hHi, hProd]

end CutCounting

end KriesellMinimallyTough
