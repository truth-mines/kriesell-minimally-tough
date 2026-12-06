module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import KriesellMinimallyTough.Defs

/-!
# Regular Graphs: Atoms, Deletable Edges, and Kriesell's Conjecture up to Degree Four

Let `G` be an `r`-regular unit-tough graph with `r ≥ 3`, and write `boundaryCard G X` for the
number of edges with exactly one end in `X`. An *atom* is a nonempty vertex set with fewer than
`r` boundary edges all of whose nonempty proper subsets have at least `r`. This module proves:

* `isUnitTough_deleteEdges_of_no_small_cut`: if every nonempty proper vertex set has at least `r`
  boundary edges, deleting any edge keeps the graph unit-tough;
* `isUnitTough_deleteEdges_of_atom` (atom theorem): if `A` is any atom and `x`, `y` are vertices
  of `A` such that at most one other vertex of `A` has a neighbour outside `A`, then deleting the
  edge `xy` keeps the graph unit-tough;
* `exists_edge_deleteEdges_isUnitTough_of_two_edge_atom`: an atom with exactly two boundary edges
  contains an edge whose deletion keeps the graph unit-tough;
* `not_isMinimallyUnitTough_of_regular`: a regular graph of degree `r ≥ 3` without a vertex set
  `X` with `2 < boundaryCard G X < r` is not minimally unit-tough; in particular no cubic and no
  4-regular graph is minimally unit-tough;
* `minDegree_eq_two_of_regular_of_isMinimallyUnitTough`: Kriesell's conjecture holds for regular
  graphs of degree at most four;
* `regular_isMinimallyUnitTough_dichotomy`: a minimally unit-tough regular graph on at least
  three vertices has degree two, or degree `r ≥ 5` and a vertex set `X` with
  `2 < boundaryCard G X < r`.

The proofs count components through *closed families*: families of pairwise disjoint nonempty
vertex sets that avoid the cut and are closed under adjacency outside the cut.
-/

set_option autoImplicit false

@[expose] public section

namespace KriesellMinimallyTough

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Closed families and component counts -/

/-- A family of pairwise disjoint nonempty vertex sets that avoid `cut` and are closed under
adjacency in `G` outside `cut`. The components of `G - cut` form such a family, and every such
family has at most as many members as `G - cut` has components. -/
structure IsClosedFamily (G : SimpleGraph V) (cut : Finset V) (fam : Finset (Finset V)) :
    Prop where
  nonempty : ∀ K ∈ fam, K.Nonempty
  not_mem_cut : ∀ K ∈ fam, ∀ x ∈ K, x ∉ cut
  disjoint : ∀ K ∈ fam, ∀ L ∈ fam, K ≠ L → Disjoint K L
  closed : ∀ K ∈ fam, ∀ x ∈ K, ∀ y, G.Adj x y → y ∈ K ∨ y ∈ cut

omit [Fintype V] in
lemma IsClosedFamily.eq_of_mem {G : SimpleGraph V} {cut : Finset V} {fam : Finset (Finset V)}
    (h : IsClosedFamily G cut fam) {K L : Finset V} (hK : K ∈ fam) (hL : L ∈ fam) {x : V}
    (hxK : x ∈ K) (hxL : x ∈ L) : K = L := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.disjoint K hK L hL hne) hxK hxL

omit [Fintype V] in
lemma IsClosedFamily.card_le_one_of_common {G : SimpleGraph V} {cut : Finset V}
    {fam : Finset (Finset V)} (h : IsClosedFamily G cut fam) {sub : Finset (Finset V)}
    (hsub : sub ⊆ fam) (z : V) (hz : ∀ K ∈ sub, z ∈ K) : sub.card ≤ 1 :=
  Finset.card_le_one.mpr fun K hK L hL => h.eq_of_mem (hsub hK) (hsub hL) (hz K hK) (hz L hL)

omit [Fintype V] [DecidableEq V] in
lemma mem_of_reachable_of_closed {G : SimpleGraph V} {cut : Finset V} {K : Finset V}
    (hClosed : ∀ x ∈ K, ∀ y, G.Adj x y → y ∈ K ∨ y ∈ cut)
    {a b : {v : V | v ∉ cut}} (hReach : (G.induce {v : V | v ∉ cut}).Reachable a b)
    (ha : (a : V) ∈ K) : (b : V) ∈ K := by
  obtain ⟨walk⟩ := hReach
  induction walk with
  | nil => exact ha
  | @cons x y z hAdj _ ih =>
    apply ih
    have hAdj' : G.Adj (x : V) (y : V) := by simpa using hAdj
    rcases hClosed _ ha _ hAdj' with hmem | hcut
    · exact hmem
    · exact absurd hcut y.2

/-- A closed family has at most as many members as `G - cut` has components. -/
lemma IsClosedFamily.card_le_compCount {G : SimpleGraph V} {cut : Finset V}
    {fam : Finset (Finset V)} (h : IsClosedFamily G cut fam) : fam.card ≤ compCount G cut := by
  classical
  rw [compCount_eq_fintype_card]
  have hChoice : ∀ K : {K // K ∈ fam}, ∃ x : V, x ∈ K.1 := fun K => h.nonempty K.1 K.2
  choose rep hRep using hChoice
  have hRepCut : ∀ K : {K // K ∈ fam}, rep K ∉ cut := fun K =>
    h.not_mem_cut K.1 K.2 _ (hRep K)
  have hInj : Function.Injective fun K : {K // K ∈ fam} =>
      (G.induce {v : V | v ∉ cut}).connectedComponentMk ⟨rep K, hRepCut K⟩ := by
    intro K L hKL
    have hReach : (G.induce {v : V | v ∉ cut}).Reachable
        ⟨rep K, hRepCut K⟩ ⟨rep L, hRepCut L⟩ := ConnectedComponent.eq.mp hKL
    have hmem : rep L ∈ K.1 :=
      mem_of_reachable_of_closed (h.closed K.1 K.2) hReach (hRep K)
    exact Subtype.ext (h.eq_of_mem K.2 L.2 hmem (hRep L))
  calc fam.card = Fintype.card {K // K ∈ fam} := (Fintype.card_coe fam).symm
    _ ≤ Fintype.card (G.induce {v : V | v ∉ cut}).ConnectedComponent :=
        Fintype.card_le_of_injective _ hInj

/-- The components of `G - cut` form a closed family that covers every vertex outside `cut`. -/
lemma exists_isClosedFamily_card_eq_compCount (G : SimpleGraph V) (cut : Finset V) :
    ∃ fam : Finset (Finset V), IsClosedFamily G cut fam ∧
      (∀ v, v ∉ cut → ∃ K ∈ fam, v ∈ K) ∧ fam.card = compCount G cut := by
  classical
  refine ⟨Finset.univ.image (compVerts G cut), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro K hK
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
    exact compVerts_nonempty c
  · intro K hK x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
    exact not_mem_cut_of_mem_compVerts hx
  · intro K hK L hL hne
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hL
    exact disjoint_compVerts fun hcd => hne (by rw [hcd])
  · intro K hK x hx y hAdj
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
    by_cases hy : y ∈ cut
    · exact Or.inr hy
    · left
      have hyMem : y ∈ compVerts G cut
          ((G.induce {w : V | w ∉ cut}).connectedComponentMk ⟨y, hy⟩) :=
        mem_compVerts_iff.mpr ⟨hy, rfl⟩
      rw [comp_eq_of_adj_mem_compVerts hx hyMem hAdj]
      exact hyMem
  · intro v hv
    exact ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      mem_compVerts_iff.mpr ⟨hv, rfl⟩⟩
  · rw [compCount_eq_fintype_card, Finset.card_image_of_injective, Finset.card_univ]
    intro c d hcd
    by_contra hne
    have hDisj := disjoint_compVerts (G := G) (cut := cut) hne
    obtain ⟨x, hx⟩ := compVerts_nonempty c
    exact Finset.disjoint_left.mp hDisj hx (hcd ▸ hx)

lemma IsUnitTough.card_le_of_isClosedFamily {G : SimpleGraph V} (hTough : IsUnitTough G)
    {cut : Finset V} {fam : Finset (Finset V)} (h : IsClosedFamily G cut fam)
    (h2 : 2 ≤ fam.card) : fam.card ≤ cut.card :=
  h.card_le_compCount.trans (hTough cut (h2.trans h.card_le_compCount))

/-- To prove unit-toughness it suffices to bound every closed family that covers the vertices
outside its cut. -/
lemma isUnitTough_of_forall_isClosedFamily {G : SimpleGraph V}
    (h : ∀ (cut : Finset V) (fam : Finset (Finset V)), IsClosedFamily G cut fam →
      (∀ v, v ∉ cut → ∃ K ∈ fam, v ∈ K) → 2 ≤ fam.card → fam.card ≤ cut.card) :
    IsUnitTough G := by
  intro cut h2
  obtain ⟨fam, hFam, hCover, hCard⟩ := exists_isClosedFamily_card_eq_compCount G cut
  rw [← hCard] at h2 ⊢
  exact h cut fam hFam hCover h2

/-- A nonempty vertex set `D` whose neighbours outside `D` all lie in a set `P` with at most one
vertex contradicts unit-toughness as soon as some vertex lies outside `D` and `P`. -/
lemma IsUnitTough.not_separated {G : SimpleGraph V} (hTough : IsUnitTough G) {D P : Finset V}
    (hD : D.Nonempty) (hDP : Disjoint D P) (hP : P.card ≤ 1) {z : V} (hzD : z ∉ D) (hzP : z ∉ P)
    (hClosed : ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v ∈ P) : False := by
  have hR_mem : ∀ v, v ∈ (D ∪ P)ᶜ ↔ v ∉ D ∧ v ∉ P := fun v => by
    rw [Finset.mem_compl, Finset.mem_union, not_or]
  have hDisj : Disjoint D (D ∪ P)ᶜ :=
    Finset.disjoint_left.mpr fun v hv hv' => ((hR_mem v).mp hv').1 hv
  have hNe : D ≠ (D ∪ P)ᶜ := by
    intro h
    obtain ⟨d, hd⟩ := hD
    exact Finset.disjoint_left.mp hDisj hd (by rw [← h]; exact hd)
  have hFam : IsClosedFamily G P {D, (D ∪ P)ᶜ} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro K hK
      rcases Finset.mem_insert.mp hK with hKD | hKR
      · rw [hKD]
        exact hD
      · rw [Finset.mem_singleton.mp hKR]
        exact ⟨z, (hR_mem z).mpr ⟨hzD, hzP⟩⟩
    · intro K hK v hv
      rcases Finset.mem_insert.mp hK with hKD | hKR
      · rw [hKD] at hv
        exact Finset.disjoint_left.mp hDP hv
      · rw [Finset.mem_singleton.mp hKR] at hv
        exact ((hR_mem v).mp hv).2
    · intro K hK L hL hKL
      rcases Finset.mem_insert.mp hK with hKD | hKR <;>
        rcases Finset.mem_insert.mp hL with hLD | hLR
      · exact absurd (hKD.trans hLD.symm) hKL
      · rw [hKD, Finset.mem_singleton.mp hLR]
        exact hDisj
      · rw [Finset.mem_singleton.mp hKR, hLD]
        exact hDisj.symm
      · exact absurd
          ((Finset.mem_singleton.mp hKR).trans (Finset.mem_singleton.mp hLR).symm) hKL
    · intro K hK u hu v hAdj
      rcases Finset.mem_insert.mp hK with hKD | hKR
      · rw [hKD] at hu ⊢
        exact hClosed u hu v hAdj
      · rw [Finset.mem_singleton.mp hKR] at hu ⊢
        by_cases hvP : v ∈ P
        · exact Or.inr hvP
        · left
          refine (hR_mem v).mpr ⟨fun hvD => ?_, hvP⟩
          rcases hClosed v hvD u hAdj.symm with h | h
          · exact ((hR_mem u).mp hu).1 h
          · exact ((hR_mem u).mp hu).2 h
  have hCard : ({D, (D ∪ P)ᶜ} : Finset (Finset V)).card = 2 := by
    rw [Finset.card_insert_of_notMem fun h => hNe (Finset.mem_singleton.mp h),
      Finset.card_singleton]
  have hle := hTough.card_le_of_isClosedFamily hFam (le_of_eq hCard.symm)
  rw [hCard] at hle
  omega

/-- A nonempty vertex set with nonempty complement that is closed under adjacency contradicts
unit-toughness. -/
lemma IsUnitTough.not_closed {G : SimpleGraph V} (hTough : IsUnitTough G) {X : Finset V}
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) (hClosed : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X) :
    False := by
  obtain ⟨z, hz⟩ := hXc
  exact hTough.not_separated (P := ∅) hX
    (Finset.disjoint_left.mpr fun v _ h => absurd h (Finset.notMem_empty v)) (by simp)
    (Finset.mem_compl.mp hz) (Finset.notMem_empty z) fun u hu v hAdj =>
      Or.inl (hClosed u hu v hAdj)

/-! ## Counting tools -/

/-- Ordered pairs `(s, y)` with `s ∈ S` and `y` adjacent to `s`. -/
def outPairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  S.biUnion fun s => (G.neighborFinset s).image fun y => (s, y)

lemma mem_outPairs {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {pr : V × V} :
    pr ∈ outPairs G S ↔ pr.1 ∈ S ∧ G.Adj pr.1 pr.2 := by
  constructor
  · intro h
    obtain ⟨s, hs, hpr⟩ := Finset.mem_biUnion.mp h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hpr
    exact ⟨hs, (G.mem_neighborFinset s y).mp hy⟩
  · rintro ⟨hs, hAdj⟩
    exact Finset.mem_biUnion.mpr
      ⟨pr.1, hs, Finset.mem_image.mpr ⟨pr.2, (G.mem_neighborFinset _ _).mpr hAdj, rfl⟩⟩

lemma card_outPairs_le {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : G.IsRegularOfDegree r) (S : Finset V) : (outPairs G S).card ≤ r * S.card := by
  calc (outPairs G S).card
      ≤ ∑ s ∈ S, ((G.neighborFinset s).image fun y => (s, y)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S, r := Finset.sum_le_sum fun s _ =>
        Finset.card_image_le.trans (le_of_eq (hReg.degree_eq s))
    _ = r * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype V] in
/-- For pairwise disjoint sets `f i` inside `W`, the fibres of `g` over the `f i` are disjoint
parts of the fibre over `W`. -/
lemma sum_card_filter_mem_le {ι β : Type*} [DecidableEq β] (idx : Finset ι)
    (f : ι → Finset V) (hDisj : ∀ i ∈ idx, ∀ j ∈ idx, i ≠ j → Disjoint (f i) (f j))
    (T : Finset β) (g : β → V) (W : Finset V) (hSub : ∀ i ∈ idx, f i ⊆ W) :
    ∑ i ∈ idx, (T.filter fun b => g b ∈ f i).card ≤ (T.filter fun b => g b ∈ W).card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro b hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp hb
    rw [Finset.mem_filter] at hbi ⊢
    exact ⟨hbi.1, hSub i hi hbi.2⟩
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hbi hbj
    exact Finset.disjoint_left.mp
      (hDisj i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij)
      (Finset.mem_filter.mp hbi).2 (Finset.mem_filter.mp hbj).2

/-- A fixed vertex lies in at most one of pairwise disjoint sets. -/
lemma sum_card_filter_singleton_le {ι : Type*} (idx : Finset ι) (f : ι → Finset V)
    (hDisj : ∀ i ∈ idx, ∀ j ∈ idx, i ≠ j → Disjoint (f i) (f j)) (z : V) :
    ∑ i ∈ idx, (({z} : Finset V).filter fun v => v ∈ f i).card ≤ 1 := by
  have h := sum_card_filter_mem_le idx f hDisj ({z} : Finset V) (fun v => v) Finset.univ
    (fun i _ => Finset.subset_univ (f i))
  exact h.trans ((Finset.card_filter_le _ _).trans (by simp))

lemma le_of_mul_le_mul_add {r m n c : ℕ} (hc : c < r) (h : r * m ≤ r * n + c) : m ≤ n := by
  by_contra hlt
  have hmul : r * (n + 1) ≤ r * m := Nat.mul_le_mul_left r (Nat.lt_of_not_le hlt)
  rw [Nat.mul_succ] at hmul
  omega

lemma le_succ_of_mul_le_mul_add {r m n c : ℕ} (hc : c < 2 * r) (h : r * m ≤ r * n + c) :
    m ≤ n + 1 := by
  by_contra hlt
  have hmul : r * (n + 2) ≤ r * m := Nat.mul_le_mul_left r (by omega)
  rw [Nat.mul_add] at hmul
  omega

/-- The charging count behind every case: if each member of a family of pairwise disjoint sets
receives at least `r` charges, where the charges are the edges from `cut` into the member plus
one for each of two fixed vertices in the member, then the family has at most `cut.card`
members. -/
lemma card_le_of_charge {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r)
    (hReg : G.IsRegularOfDegree r) {cut : Finset V} {fam : Finset (Finset V)}
    (hDisj : ∀ K ∈ fam, ∀ L ∈ fam, K ≠ L → Disjoint K L) (x y : V)
    (hCharge : ∀ K ∈ fam, r ≤ ((outPairs G cut).filter fun pr => pr.2 ∈ K).card
        + (({x} : Finset V).filter fun z => z ∈ K).card
        + (({y} : Finset V).filter fun z => z ∈ K).card) :
    fam.card ≤ cut.card := by
  have hPairs : ∑ K ∈ fam, ((outPairs G cut).filter fun pr => pr.2 ∈ K).card
      ≤ (outPairs G cut).card :=
    (sum_card_filter_mem_le fam (fun K => K) hDisj (outPairs G cut) (fun pr => pr.2)
      Finset.univ (fun K _ => Finset.subset_univ K)).trans (Finset.card_filter_le _ _)
  have hX : ∑ K ∈ fam, (({x} : Finset V).filter fun z => z ∈ K).card ≤ 1 :=
    sum_card_filter_singleton_le fam (fun K => K) hDisj x
  have hY : ∑ K ∈ fam, (({y} : Finset V).filter fun z => z ∈ K).card ≤ 1 :=
    sum_card_filter_singleton_le fam (fun K => K) hDisj y
  have hSum : r * fam.card ≤ r * cut.card + 2 := by
    calc r * fam.card = ∑ _K ∈ fam, r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ fam, (((outPairs G cut).filter fun pr => pr.2 ∈ K).card
            + (({x} : Finset V).filter fun z => z ∈ K).card
            + (({y} : Finset V).filter fun z => z ∈ K).card) := Finset.sum_le_sum hCharge
      _ = ∑ K ∈ fam, ((outPairs G cut).filter fun pr => pr.2 ∈ K).card
            + ∑ K ∈ fam, (({x} : Finset V).filter fun z => z ∈ K).card
            + ∑ K ∈ fam, (({y} : Finset V).filter fun z => z ∈ K).card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ r * cut.card + 2 := by
          have := card_outPairs_le hReg cut
          omega
  exact le_of_mul_le_mul_add (by omega) hSum

/-! ## Case 1: no small edge cut -/

lemma closedFamily_card_le_of_no_small_cut {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 3 ≤ r) (hReg : G.IsRegularOfDegree r)
    (hCut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → r ≤ boundaryCard G X)
    {a b : V} {cut : Finset V} {fam : Finset (Finset V)}
    (hFam : IsClosedFamily (G.deleteEdges {s(a, b)}) cut fam) (h2 : 2 ≤ fam.card) :
    fam.card ≤ cut.card := by
  have hBound : ∀ K ∈ fam, boundaryCard G K ≤
      ((outPairs G cut).filter fun pr => pr.2 ∈ K).card
        + (({a} : Finset V).filter fun z => z ∈ K).card
        + (({b} : Finset V).filter fun z => z ∈ K).card := by
    intro K hK
    have hSub : G.interedges K Kᶜ ⊆
        (((outPairs G cut).filter fun pr => pr.2 ∈ K).image Prod.swap
          ∪ ((({a} : Finset V).filter fun z => z ∈ K).image fun z => (z, b)))
          ∪ ((({b} : Finset V).filter fun z => z ∈ K).image fun z => (z, a)) := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy, hAdj⟩ := G.mk_mem_interedges_iff.mp hxy
      have hyK : y ∉ K := Finset.mem_compl.mp hy
      by_cases hEdge : s(x, y) = s(a, b)
      · rcases Sym2.eq_iff.mp hEdge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx⟩, rfl⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx⟩, rfl⟩
      · have hH : (G.deleteEdges {s(a, b)}).Adj x y :=
          deleteEdges_singleton_adj.mpr ⟨hAdj, hEdge⟩
        rcases hFam.closed K hK x hx y hH with hyIn | hyCut
        · exact absurd hyIn hyK
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr
            ⟨(y, x), Finset.mem_filter.mpr ⟨mem_outPairs.mpr ⟨hyCut, hAdj.symm⟩, hx⟩, rfl⟩
    calc boundaryCard G K ≤ _ := Finset.card_le_card hSub
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
          Finset.card_image_le)
  have hEach : ∀ K ∈ fam, r ≤ boundaryCard G K := by
    intro K hK
    apply hCut K (hFam.nonempty K hK)
    intro hUniv
    obtain ⟨L, hL, hLK⟩ : ∃ L ∈ fam, L ≠ K := by
      by_contra hno
      push Not at hno
      have hle : fam.card ≤ 1 :=
        Finset.card_le_one.mpr fun K₁ h₁ K₂ h₂ => (hno K₁ h₁).trans (hno K₂ h₂).symm
      omega
    obtain ⟨x, hx⟩ := hFam.nonempty L hL
    exact hLK (hFam.eq_of_mem hL hK hx (hUniv ▸ Finset.mem_univ x))
  exact card_le_of_charge hr hReg hFam.disjoint a b fun K hK => (hEach K hK).trans (hBound K hK)

/-- **Case 1.** In an `r`-regular graph with `r ≥ 3` in which every nonempty proper vertex set
has at least `r` boundary edges, deleting any edge leaves a unit-tough graph. -/
theorem isUnitTough_deleteEdges_of_no_small_cut {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 3 ≤ r) (hReg : G.IsRegularOfDegree r)
    (hCut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → r ≤ boundaryCard G X) :
    ∀ e ∈ G.edgeSet, IsUnitTough (G.deleteEdges {e}) := by
  intro e _
  induction e using Sym2.ind with
  | _ a b =>
    apply isUnitTough_of_forall_isClosedFamily
    intro cut fam hFam _ h2
    exact closedFamily_card_le_of_no_small_cut hr hReg hCut hFam h2

/-! ## Unit-toughness excludes edge cuts with at most one edge -/

/-- In a unit-tough `r`-regular graph with `r ≥ 3`, every nonempty proper vertex set has at least
two boundary edges. -/
lemma two_le_boundaryCard {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r)
    (hReg : G.IsRegularOfDegree r) (hTough : IsUnitTough G) {X : Finset V}
    (hX : X.Nonempty) (hXuniv : X ≠ Finset.univ) : 2 ≤ boundaryCard G X := by
  by_contra hlt
  have hXc : Xᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => hXuniv ((Finset.compl_eq_empty_iff X).mp h)
  have h01 : boundaryCard G X = 0 ∨ boundaryCard G X = 1 := by omega
  rcases h01 with h0 | h1
  · have hEmpty : G.interedges X Xᶜ = ∅ := Finset.card_eq_zero.mp h0
    refine hTough.not_closed hX hXc fun x hx y hAdj => ?_
    by_contra hy
    have hmem : (x, y) ∈ G.interedges X Xᶜ :=
      G.mk_mem_interedges_iff.mpr ⟨hx, Finset.mem_compl.mpr hy, hAdj⟩
    rw [hEmpty] at hmem
    exact Finset.notMem_empty _ hmem
  · obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_eq_one.mp h1
    have hmem : (x, y) ∈ G.interedges X Xᶜ := by
      rw [hxy]
      exact Finset.mem_singleton_self _
    obtain ⟨hxX, -, -⟩ := G.mk_mem_interedges_iff.mp hmem
    have hOnly : ∀ a ∈ X, ∀ b, G.Adj a b → b ∉ X → a = x ∧ b = y := by
      intro a ha b hAdj hb
      have hab : (a, b) ∈ G.interedges X Xᶜ :=
        G.mk_mem_interedges_iff.mpr ⟨ha, Finset.mem_compl.mpr hb, hAdj⟩
      rw [hxy, Finset.mem_singleton] at hab
      exact Prod.mk.inj hab
    have hErase : (X.erase x).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hsub : G.neighborFinset x ⊆ {y} := by
        intro z hz
        have hAdj := (G.mem_neighborFinset x z).mp hz
        by_cases hzX : z ∈ X
        · have hzE : z ∈ X.erase x := Finset.mem_erase.mpr ⟨hAdj.ne', hzX⟩
          rw [hE] at hzE
          exact absurd hzE (Finset.notMem_empty _)
        · exact Finset.mem_singleton.mpr (hOnly x hxX z hAdj hzX).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      have hdeg : (G.neighborFinset x).card = r := hReg.degree_eq x
      omega
    obtain ⟨z, hz⟩ := hErase
    refine hTough.not_separated (D := Xᶜ) (P := {x}) hXc ?_
      (le_of_eq (Finset.card_singleton x)) (z := z)
      (fun h => Finset.mem_compl.mp h (Finset.mem_of_mem_erase hz))
      (fun h => Finset.ne_of_mem_erase hz (Finset.mem_singleton.mp h)) ?_
    · exact Finset.disjoint_left.mpr fun v hv hv' =>
        Finset.mem_compl.mp hv (by rw [Finset.mem_singleton.mp hv']; exact hxX)
    · intro a ha b hAdj
      by_cases hbX : b ∈ X
      · exact Or.inr (Finset.mem_singleton.mpr
          (hOnly b hbX a hAdj.symm (Finset.mem_compl.mp ha)).1)
      · exact Or.inl (Finset.mem_compl.mpr hbX)

/-! ## Atoms -/

/-- `A` is an atom for the degree `r`: a nonempty vertex set with fewer than `r` boundary edges
all of whose nonempty proper subsets have at least `r` boundary edges. For a nonempty vertex type
and `0 < r`, the whole vertex set is an atom exactly when no nonempty proper vertex set has fewer
than `r` boundary edges. -/
def IsAtom (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (A : Finset V) : Prop :=
  A.Nonempty ∧ boundaryCard G A < r ∧
    ∀ X : Finset V, X.Nonempty → X ⊂ A → r ≤ boundaryCard G X

/-- In an atom, no vertex is an end of more than half of the boundary edges. -/
lemma two_mul_card_neighborFinset_sdiff_le_of_isAtom {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hReg : G.IsRegularOfDegree r) {A : Finset V} (hAtom : IsAtom G r A) {a : V}
    (ha : a ∈ A) :
    2 * (G.neighborFinset a \ A).card ≤ boundaryCard G A := by
  obtain ⟨-, hAk, hAmin⟩ := hAtom
  have hj : (G.neighborFinset a \ A).card
      ≤ ((G.interedges A Aᶜ).filter fun pr => pr.1 = a).card := by
    have hSub : ((G.neighborFinset a \ A).image fun b => (a, b)) ⊆
        (G.interedges A Aᶜ).filter fun pr => pr.1 = a := by
      intro pr hpr
      obtain ⟨b, hb, hpb⟩ := Finset.mem_image.mp hpr
      obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.mp hb
      rw [← hpb]
      exact Finset.mem_filter.mpr ⟨G.mk_mem_interedges_iff.mpr
        ⟨ha, Finset.mem_compl.mpr hb2, (G.mem_neighborFinset a b).mp hb1⟩, rfl⟩
    calc (G.neighborFinset a \ A).card
        = ((G.neighborFinset a \ A).image fun b => (a, b)).card :=
          (Finset.card_image_of_injective _ (Prod.mk_right_injective a)).symm
      _ ≤ _ := Finset.card_le_card hSub
  have hSplit : ((G.interedges A Aᶜ).filter fun pr => pr.1 = a).card
      + ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 = a).card
      = (G.interedges A Aᶜ).card := Finset.card_filter_add_card_filter_not _
  have hDeg : (G.neighborFinset a \ A).card + (G.neighborFinset a ∩ A).card = r := by
    rw [Finset.card_sdiff_add_card_inter]
    exact hReg.degree_eq a
  have hk : boundaryCard G A = (G.interedges A Aᶜ).card := rfl
  -- a single vertex has `r` boundary edges, so an atom has at least two vertices
  have hXne : (A.erase a).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hInter : G.neighborFinset a ∩ A = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨b, hb⟩
      obtain ⟨hbN, hbA⟩ := Finset.mem_inter.mp hb
      have hmem : b ∈ A.erase a :=
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset a b).mp hbN).ne', hbA⟩
      rw [hE] at hmem
      exact Finset.notMem_empty _ hmem
    rw [hInter, Finset.card_empty] at hDeg
    omega
  have hge := hAmin _ hXne (Finset.erase_ssubset ha)
  have hle : boundaryCard G (A.erase a)
      ≤ ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 = a).card
        + (G.neighborFinset a ∩ A).card := by
    have hSub : G.interedges (A.erase a) (A.erase a)ᶜ ⊆
        ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 = a)
          ∪ (G.neighborFinset a ∩ A).image fun u => (u, a) := by
      rintro ⟨u, v⟩ huv
      obtain ⟨hu, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp huv
      obtain ⟨hua, huA⟩ := Finset.mem_erase.mp hu
      rw [Finset.mem_compl] at hv
      by_cases hvA : v ∈ A
      · have hva : v = a := by
          by_contra h
          exact hv (Finset.mem_erase.mpr ⟨h, hvA⟩)
        rw [hva] at hAdj ⊢
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a u).mpr hAdj.symm, huA⟩, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨G.mk_mem_interedges_iff.mpr ⟨huA, Finset.mem_compl.mpr hvA, hAdj⟩, hua⟩)
    exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add le_rfl Finset.card_image_le))
  omega

/-- The counting core of the atom theorem, stated for closed families of `G - xy`. -/
lemma closedFamily_card_le_of_atom {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 3 ≤ r) (hReg : G.IsRegularOfDegree r) (hTough : IsUnitTough G)
    {A : Finset V} (hAtom : IsAtom G r A) {x y : V} (hxA : x ∈ A) (hyA : y ∈ A)
    (hTerm : ((A \ {x, y}).filter fun a => ∃ b, b ∉ A ∧ G.Adj a b).card ≤ 1)
    {cut : Finset V} {fam : Finset (Finset V)}
    (hFam : IsClosedFamily (G.deleteEdges {s(x, y)}) cut fam)
    (hCover : ∀ v, v ∉ cut → ∃ K ∈ fam, v ∈ K) (h2 : 2 ≤ fam.card) :
    fam.card ≤ cut.card := by
  obtain ⟨-, hAk, hAmin⟩ := hAtom
  have hkDef : boundaryCard G A = (G.interedges A Aᶜ).card := rfl
  by_cases hEasy : x ∈ cut ∨ y ∈ cut ∨ ∃ K ∈ fam, x ∈ K ∧ y ∈ K
  · -- the family is closed in `G` itself
    refine hTough.card_le_of_isClosedFamily
      ⟨hFam.nonempty, hFam.not_mem_cut, hFam.disjoint, ?_⟩ h2
    intro K hK u hu v hAdj
    by_cases hEdge : s(u, v) = s(x, y)
    · rcases Sym2.eq_iff.mp hEdge with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · rcases hEasy with h | h | ⟨K', hK', hxK', hyK'⟩
        · exact absurd (by rw [hux]; exact h) (hFam.not_mem_cut K hK u hu)
        · exact Or.inr (by rw [hvy]; exact h)
        · left
          have hKK : K' = K := hFam.eq_of_mem hK' hK hxK' (by rw [← hux]; exact hu)
          rw [hvy, ← hKK]
          exact hyK'
      · rcases hEasy with h | h | ⟨K', hK', hxK', hyK'⟩
        · exact Or.inr (by rw [hvx]; exact h)
        · exact absurd (by rw [huy]; exact h) (hFam.not_mem_cut K hK u hu)
        · left
          have hKK : K' = K := hFam.eq_of_mem hK' hK hyK' (by rw [← huy]; exact hu)
          rw [hvx, ← hKK]
          exact hxK'
    · exact hFam.closed K hK u hu v (deleteEdges_singleton_adj.mpr ⟨hAdj, hEdge⟩)
  · have hxCut : x ∉ cut := fun h => hEasy (Or.inl h)
    have hyCut : y ∉ cut := fun h => hEasy (Or.inr (Or.inl h))
    have hSep : ∀ K ∈ fam, x ∈ K → y ∉ K := fun K hK hx hy =>
      hEasy (Or.inr (Or.inr ⟨K, hK, hx, hy⟩))
    -- an edge of `G` leaving a member ends in the cut or is the deleted edge
    have hCross : ∀ K ∈ fam, ∀ u ∈ K, ∀ v, G.Adj u v →
        v ∈ K ∨ v ∈ cut ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
      intro K hK u hu v hAdj
      by_cases hEdge : s(u, v) = s(x, y)
      · rcases Sym2.eq_iff.mp hEdge with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases hFam.closed K hK u hu v (deleteEdges_singleton_adj.mpr ⟨hAdj, hEdge⟩) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    obtain ⟨Kx, hKx, hxKx⟩ := hCover x hxCut
    have hyKx : y ∉ Kx := hSep Kx hKx hxKx
    -- step 0: the cut meets `A`
    have hSA : (cut ∩ A).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hAcut : ∀ a ∈ A, a ∉ cut := by
        intro a ha hc
        have hmem : a ∈ cut ∩ A := Finset.mem_inter.mpr ⟨hc, ha⟩
        rw [hE] at hmem
        exact Finset.notMem_empty _ hmem
      have hPne : (Kx ∩ A).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxKx, hxA⟩⟩
      have hPss : Kx ∩ A ⊂ A :=
        ⟨Finset.inter_subset_right, fun h => hyKx (Finset.mem_inter.mp (h hyA)).1⟩
      have hQne : (A \ Kx).Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyKx⟩⟩
      have hQss : A \ Kx ⊂ A :=
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hxA)).2 hxKx⟩
      have hP := hAmin _ hPne hPss
      have hQ := hAmin _ hQne hQss
      have hPle : boundaryCard G (Kx ∩ A)
          ≤ ((G.interedges A Aᶜ).filter fun pr => pr.1 ∈ Kx).card + 1 := by
        have hSub : G.interedges (Kx ∩ A) (Kx ∩ A)ᶜ ⊆
            ((G.interedges A Aᶜ).filter fun pr => pr.1 ∈ Kx) ∪ {(x, y)} := by
          rintro ⟨u, v⟩ huv
          obtain ⟨hu, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp huv
          obtain ⟨huK, huA⟩ := Finset.mem_inter.mp hu
          rw [Finset.mem_compl] at hv
          by_cases hvA : v ∈ A
          · have hvK : v ∉ Kx := fun h => hv (Finset.mem_inter.mpr ⟨h, hvA⟩)
            rcases hCross Kx hKx u huK v hAdj with h | h | ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact absurd h hvK
            · exact absurd h (hAcut v hvA)
            · rw [h1, h2]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact absurd (by rw [← h1]; exact huK) hyKx
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨G.mk_mem_interedges_iff.mpr ⟨huA, Finset.mem_compl.mpr hvA, hAdj⟩, huK⟩)
        refine (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans ?_)
        rw [Finset.card_singleton]
      have hQle : boundaryCard G (A \ Kx)
          ≤ ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 ∈ Kx).card + 1 := by
        have hSub : G.interedges (A \ Kx) (A \ Kx)ᶜ ⊆
            ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 ∈ Kx) ∪ {(y, x)} := by
          rintro ⟨u, v⟩ huv
          obtain ⟨hu, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp huv
          obtain ⟨huA, huK⟩ := Finset.mem_sdiff.mp hu
          rw [Finset.mem_compl] at hv
          by_cases hvA : v ∈ A
          · have hvK : v ∈ Kx := by
              by_contra h
              exact hv (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
            rcases hCross Kx hKx v hvK u hAdj.symm with h | h | ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact absurd h huK
            · exact absurd h (hAcut u huA)
            · rw [h1, h2]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact absurd (by rw [← h1]; exact hvK) hyKx
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨G.mk_mem_interedges_iff.mpr ⟨huA, Finset.mem_compl.mpr hvA, hAdj⟩, huK⟩)
        refine (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans ?_)
        rw [Finset.card_singleton]
      have hSplit : ((G.interedges A Aᶜ).filter fun pr => pr.1 ∈ Kx).card
          + ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 ∈ Kx).card
          = (G.interedges A Aᶜ).card := Finset.card_filter_add_card_filter_not _
      omega
    obtain ⟨s₀, hs₀⟩ := hSA
    obtain ⟨hs₀cut, hs₀A⟩ := Finset.mem_inter.mp hs₀
    -- members meeting `A` and members inside the complement
    obtain ⟨typeA, hTypeA⟩ : ∃ F : Finset (Finset V),
        F = fam.filter fun K => (K ∩ A).Nonempty := ⟨_, rfl⟩
    obtain ⟨typeB, hTypeB⟩ : ∃ F : Finset (Finset V),
        F = fam.filter fun K => ¬ (K ∩ A).Nonempty := ⟨_, rfl⟩
    have hCardSplit : typeA.card + typeB.card = fam.card := by
      rw [hTypeA, hTypeB]
      exact Finset.card_filter_add_card_filter_not _
    have hA_mem : ∀ K, K ∈ typeA ↔ K ∈ fam ∧ (K ∩ A).Nonempty := fun K => by
      rw [hTypeA, Finset.mem_filter]
    have hB_mem : ∀ K, K ∈ typeB ↔ K ∈ fam ∧ ¬ (K ∩ A).Nonempty := fun K => by
      rw [hTypeB, Finset.mem_filter]
    have hDisjPieces : ∀ K ∈ typeA, ∀ L ∈ typeA, K ≠ L → Disjoint (K ∩ A) (L ∩ A) :=
      fun K hK L hL hKL =>
        (hFam.disjoint K ((hA_mem K).mp hK).1 L ((hA_mem L).mp hL).1 hKL).mono
          Finset.inter_subset_left Finset.inter_subset_left
    -- step (i): counting the pieces of the members that meet `A`
    have hPieceBound : ∀ K ∈ typeA, boundaryCard G (K ∩ A) ≤
        ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.1 ∈ K ∩ A).card
          + (({x} : Finset V).filter fun z => z ∈ K ∩ A).card
          + (({y} : Finset V).filter fun z => z ∈ K ∩ A).card := by
      intro K hK
      obtain ⟨hKfam, -⟩ := (hA_mem K).mp hK
      have hSub : G.interedges (K ∩ A) (K ∩ A)ᶜ ⊆
          (((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.1 ∈ K ∩ A)
            ∪ ((({x} : Finset V).filter fun z => z ∈ K ∩ A).image fun z => (z, y)))
            ∪ ((({y} : Finset V).filter fun z => z ∈ K ∩ A).image fun z => (z, x)) := by
        rintro ⟨u, v⟩ huv
        obtain ⟨hu, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp huv
        obtain ⟨huK, huA⟩ := Finset.mem_inter.mp hu
        rw [Finset.mem_compl] at hv
        have huCut : u ∉ cut := hFam.not_mem_cut K hKfam u huK
        have hIn : v ∉ A \ cut → (u, v) ∈
            (G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.1 ∈ K ∩ A := fun hv' =>
          Finset.mem_filter.mpr ⟨G.mk_mem_interedges_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨huA, huCut⟩, Finset.mem_compl.mpr hv', hAdj⟩, hu⟩
        rcases hCross K hKfam u huK v hAdj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hIn fun hv' =>
            hv (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hv').1⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hIn fun hv' =>
            (Finset.mem_sdiff.mp hv').2 h))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr h1, hu⟩, ?_⟩))
          rw [h2]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr h1, hu⟩, ?_⟩)
          rw [h2]
      exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans
          (Nat.add_le_add le_rfl Finset.card_image_le)) Finset.card_image_le))
    have hSumA : r * typeA.card ≤ boundaryCard G (A \ cut) + 2 := by
      have hEach : ∀ K ∈ typeA, r ≤ boundaryCard G (K ∩ A) := by
        intro K hK
        obtain ⟨hKfam, hKne⟩ := (hA_mem K).mp hK
        exact hAmin _ hKne ⟨Finset.inter_subset_right, fun h =>
          hFam.not_mem_cut K hKfam s₀ (Finset.mem_inter.mp (h hs₀A)).1 hs₀cut⟩
      have h1 : ∑ K ∈ typeA,
          ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.1 ∈ K ∩ A).card
          ≤ (G.interedges (A \ cut) (A \ cut)ᶜ).card :=
        (sum_card_filter_mem_le typeA (fun K => K ∩ A) hDisjPieces
          (G.interedges (A \ cut) (A \ cut)ᶜ) (fun pr => pr.1) Finset.univ
          (fun K _ => Finset.subset_univ _)).trans (Finset.card_filter_le _ _)
      have h2x : ∑ K ∈ typeA, (({x} : Finset V).filter fun z => z ∈ K ∩ A).card ≤ 1 :=
        sum_card_filter_singleton_le typeA (fun K => K ∩ A) hDisjPieces x
      have h2y : ∑ K ∈ typeA, (({y} : Finset V).filter fun z => z ∈ K ∩ A).card ≤ 1 :=
        sum_card_filter_singleton_le typeA (fun K => K ∩ A) hDisjPieces y
      have hDef : boundaryCard G (A \ cut) = (G.interedges (A \ cut) (A \ cut)ᶜ).card := rfl
      calc r * typeA.card = ∑ _K ∈ typeA, r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ K ∈ typeA, boundaryCard G (K ∩ A) := Finset.sum_le_sum hEach
        _ ≤ ∑ K ∈ typeA,
              (((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.1 ∈ K ∩ A).card
                + (({x} : Finset V).filter fun z => z ∈ K ∩ A).card
                + (({y} : Finset V).filter fun z => z ∈ K ∩ A).card) :=
            Finset.sum_le_sum hPieceBound
        _ = ∑ K ∈ typeA,
              ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.1 ∈ K ∩ A).card
              + ∑ K ∈ typeA, (({x} : Finset V).filter fun z => z ∈ K ∩ A).card
              + ∑ K ∈ typeA, (({y} : Finset V).filter fun z => z ∈ K ∩ A).card := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ boundaryCard G (A \ cut) + 2 := by omega
    have hOutBound : boundaryCard G (A \ cut)
          + 2 * ((G.interedges A Aᶜ).filter fun pr => pr.1 ∈ cut).card
        ≤ r * (cut ∩ A).card + boundaryCard G A := by
      have hIn : ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.2 ∈ A).card
          ≤ ((outPairs G (cut ∩ A)).filter fun pr => pr.2 ∈ A).card := by
        have hSub : ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.2 ∈ A) ⊆
            ((outPairs G (cut ∩ A)).filter fun pr => pr.2 ∈ A).image Prod.swap := by
          rintro ⟨u, v⟩ huv
          obtain ⟨hmem, hvA⟩ := Finset.mem_filter.mp huv
          obtain ⟨hu, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp hmem
          obtain ⟨huA, -⟩ := Finset.mem_sdiff.mp hu
          rw [Finset.mem_compl] at hv
          have hvCut : v ∈ cut := by
            by_contra h
            exact hv (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
          exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
            ⟨mem_outPairs.mpr ⟨Finset.mem_inter.mpr ⟨hvCut, hvA⟩, hAdj.symm⟩, huA⟩, rfl⟩
        exact (Finset.card_le_card hSub).trans Finset.card_image_le
      have hOut : ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => ¬ pr.2 ∈ A).card
          ≤ ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 ∈ cut).card := by
        apply Finset.card_le_card
        rintro ⟨u, v⟩ huv
        obtain ⟨hmem, hvA⟩ := Finset.mem_filter.mp huv
        obtain ⟨hu, -, hAdj⟩ := G.mk_mem_interedges_iff.mp hmem
        obtain ⟨huA, huCut⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_filter.mpr
          ⟨G.mk_mem_interedges_iff.mpr ⟨huA, Finset.mem_compl.mpr hvA, hAdj⟩, huCut⟩
      have hT : ((G.interedges A Aᶜ).filter fun pr => pr.1 ∈ cut).card
          ≤ ((outPairs G (cut ∩ A)).filter fun pr => ¬ pr.2 ∈ A).card := by
        apply Finset.card_le_card
        rintro ⟨u, v⟩ huv
        obtain ⟨hmem, huCut⟩ := Finset.mem_filter.mp huv
        obtain ⟨huA, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp hmem
        exact Finset.mem_filter.mpr
          ⟨mem_outPairs.mpr ⟨Finset.mem_inter.mpr ⟨huCut, huA⟩, hAdj⟩, Finset.mem_compl.mp hv⟩
      have hS1 : ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => pr.2 ∈ A).card
          + ((G.interedges (A \ cut) (A \ cut)ᶜ).filter fun pr => ¬ pr.2 ∈ A).card
          = (G.interedges (A \ cut) (A \ cut)ᶜ).card := Finset.card_filter_add_card_filter_not _
      have hS2 : ((outPairs G (cut ∩ A)).filter fun pr => pr.2 ∈ A).card
          + ((outPairs G (cut ∩ A)).filter fun pr => ¬ pr.2 ∈ A).card
          = (outPairs G (cut ∩ A)).card := Finset.card_filter_add_card_filter_not _
      have hS3 : ((G.interedges A Aᶜ).filter fun pr => pr.1 ∈ cut).card
          + ((G.interedges A Aᶜ).filter fun pr => ¬ pr.1 ∈ cut).card
          = (G.interedges A Aᶜ).card := Finset.card_filter_add_card_filter_not _
      have hO := card_outPairs_le hReg (cut ∩ A)
      have hDef : boundaryCard G (A \ cut) = (G.interedges (A \ cut) (A \ cut)ᶜ).card := rfl
      omega
    -- terminals of `A` inside the cut
    obtain ⟨TS, hTSdef⟩ : ∃ F : Finset V,
        F = cut.filter fun a => a ∈ A ∧ ∃ b, b ∉ A ∧ G.Adj a b := ⟨_, rfl⟩
    have hTS_mem : ∀ a, a ∈ TS ↔ a ∈ cut ∧ a ∈ A ∧ ∃ b, b ∉ A ∧ G.Adj a b := fun a => by
      rw [hTSdef, Finset.mem_filter]
    have hTScard : TS.card ≤ 1 := by
      refine le_trans (Finset.card_le_card ?_) hTerm
      intro a ha
      obtain ⟨haCut, haA, hEx⟩ := (hTS_mem a).mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, ?_⟩, hEx⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hxCut (by rw [← h]; exact haCut)
      · exact hyCut (by rw [← h]; exact haCut)
    have hTSpos : TS.Nonempty →
        1 ≤ ((G.interedges A Aᶜ).filter fun pr => pr.1 ∈ cut).card := by
      rintro ⟨a, ha⟩
      obtain ⟨haCut, haA, b, hbA, hAdj⟩ := (hTS_mem a).mp ha
      exact Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨G.mk_mem_interedges_iff.mpr ⟨haA, Finset.mem_compl.mpr hbA, hAdj⟩, haCut⟩⟩
    -- step (ii): members inside the complement of `A`
    have hBcount : typeB = ∅ ∨ typeB.card + 1 ≤ (cut \ A).card + TS.card := by
      by_cases hBe : typeB = ∅
      · exact Or.inl hBe
      · right
        have hBprop : ∀ K ∈ typeB, K ∈ fam ∧ ∀ u ∈ K, u ∉ A := by
          intro K hK
          obtain ⟨hKfam, hKA⟩ := (hB_mem K).mp hK
          exact ⟨hKfam, fun u hu huA => hKA ⟨u, Finset.mem_inter.mpr ⟨hu, huA⟩⟩⟩
        have hCutSub : ∀ v, v ∈ cut \ A ∪ TS → v ∈ cut := by
          intro v hv
          rcases Finset.mem_union.mp hv with h | h
          · exact (Finset.mem_sdiff.mp h).1
          · exact ((hTS_mem v).mp h).1
        have hClosedB : ∀ K ∈ typeB, ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K ∨ v ∈ cut \ A ∪ TS := by
          intro K hK u hu v hAdj
          obtain ⟨hKfam, hKA⟩ := hBprop K hK
          have huA := hKA u hu
          rcases hCross K hKfam u hu v hAdj with h | h | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h
          · right
            by_cases hvA : v ∈ A
            · exact Finset.mem_union_right _ ((hTS_mem v).mpr ⟨h, hvA, u, huA, hAdj.symm⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hvA⟩)
          · exact absurd (by rw [h1]; exact hxA) huA
          · exact absurd (by rw [h1]; exact hyA) huA
        obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : Finset V,
            K₀ = ((cut \ A ∪ TS) ∪ typeB.biUnion fun K => K)ᶜ := ⟨_, rfl⟩
        have hK₀_mem : ∀ v, v ∈ K₀ ↔ v ∉ cut \ A ∪ TS ∧ ∀ K ∈ typeB, v ∉ K := by
          intro v
          rw [hK₀def, Finset.mem_compl, Finset.mem_union, Finset.mem_biUnion]
          constructor
          · intro h
            exact ⟨fun h1 => h (Or.inl h1), fun K hK hvK => h (Or.inr ⟨K, hK, hvK⟩)⟩
          · rintro ⟨h1, h2'⟩ (h | ⟨K, hK, hvK⟩)
            · exact h1 h
            · exact h2' K hK hvK
        have hxK₀ : x ∈ K₀ := (hK₀_mem x).mpr
          ⟨fun h => hxCut (hCutSub x h), fun K hK hxK => (hBprop K hK).2 x hxK hxA⟩
        have hK₀notin : K₀ ∉ typeB := fun h => (hBprop K₀ h).2 x hxK₀ hxA
        have hFamB : IsClosedFamily G (cut \ A ∪ TS) (insert K₀ typeB) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro K hK
            rcases Finset.mem_insert.mp hK with hK0 | hKB
            · rw [hK0]
              exact ⟨x, hxK₀⟩
            · exact hFam.nonempty K (hBprop K hKB).1
          · intro K hK v hv
            rcases Finset.mem_insert.mp hK with hK0 | hKB
            · rw [hK0] at hv
              exact ((hK₀_mem v).mp hv).1
            · exact fun h => hFam.not_mem_cut K (hBprop K hKB).1 v hv (hCutSub v h)
          · intro K hK L hL hKL
            rcases Finset.mem_insert.mp hK with hK0 | hKB <;>
              rcases Finset.mem_insert.mp hL with hL0 | hLB
            · exact absurd (hK0.trans hL0.symm) hKL
            · rw [hK0]
              exact Finset.disjoint_left.mpr fun v hv hvL => ((hK₀_mem v).mp hv).2 L hLB hvL
            · rw [hL0]
              exact Finset.disjoint_left.mpr fun v hvK hv => ((hK₀_mem v).mp hv).2 K hKB hvK
            · exact hFam.disjoint K (hBprop K hKB).1 L (hBprop L hLB).1 hKL
          · intro K hK u hu v hAdj
            rcases Finset.mem_insert.mp hK with hK0 | hKB
            · rw [hK0] at hu ⊢
              by_cases hvCut : v ∈ cut \ A ∪ TS
              · exact Or.inr hvCut
              · left
                refine (hK₀_mem v).mpr ⟨hvCut, fun L hL hvL => ?_⟩
                rcases hClosedB L hL v hvL u hAdj.symm with h | h
                · exact ((hK₀_mem u).mp hu).2 L hL h
                · exact ((hK₀_mem u).mp hu).1 h
            · exact hClosedB K hKB u hu v hAdj
        have hCardB : (insert K₀ typeB).card = typeB.card + 1 :=
          Finset.card_insert_of_notMem hK₀notin
        have hpos : 1 ≤ typeB.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBe)
        have hle := hTough.card_le_of_isClosedFamily hFamB (by omega)
        have hU : (cut \ A ∪ TS).card ≤ (cut \ A).card + TS.card := Finset.card_union_le _ _
        omega
    -- step (iii): no cut vertex outside `A` and no terminal in the cut
    have hCase3 : cut \ A = ∅ → TS = ∅ → fam.card ≤ cut.card := by
      intro hSB hTSe
      have hCutA : ∀ v, v ∈ cut → v ∈ A := by
        intro v hv
        by_contra hvA
        have hmem : v ∈ cut \ A := Finset.mem_sdiff.mpr ⟨hv, hvA⟩
        rw [hSB] at hmem
        exact Finset.notMem_empty _ hmem
      by_cases hk : boundaryCard G A = 0
      · have hBe : typeB.card = 0 := by
          rcases hBcount with h | h
          · rw [h, Finset.card_empty]
          · rw [hSB, hTSe, Finset.card_empty] at h
            omega
        have hmul : r * typeA.card ≤ r * (cut ∩ A).card + 2 := by omega
        have hAle : typeA.card ≤ (cut ∩ A).card := le_of_mul_le_mul_add (by omega) hmul
        have hInter : (cut ∩ A).card ≤ cut.card := Finset.card_le_card Finset.inter_subset_left
        omega
      · obtain ⟨⟨a₀, b₀⟩, hab⟩ : (G.interedges A Aᶜ).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
        obtain ⟨ha₀A, hb₀A, hAdj₀⟩ := G.mk_mem_interedges_iff.mp hab
        rw [Finset.mem_compl] at hb₀A
        have hb₀Cut : b₀ ∉ cut := fun h => hb₀A (hCutA b₀ h)
        obtain ⟨C₀, hC₀, hb₀C₀⟩ := hCover b₀ hb₀Cut
        -- the neighbours of a vertex outside `A` lie in its member
        have hOutNbr : ∀ K ∈ fam, ∀ d ∈ K, d ∉ A → ∀ v, G.Adj d v → v ∈ K := by
          intro K hK d hd hdA v hAdj
          rcases hCross K hK d hd v hAdj with h | h | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact h
          · have hmem : v ∈ TS := (hTS_mem v).mpr ⟨h, hCutA v h, d, hdA, hAdj.symm⟩
            rw [hTSe] at hmem
            exact absurd hmem (Finset.notMem_empty _)
          · exact absurd (by rw [h1]; exact hxA) hdA
          · exact absurd (by rw [h1]; exact hyA) hdA
        -- the vertices of `A` with a neighbour outside `A`: at most three
        obtain ⟨T, hTdef⟩ : ∃ F : Finset V,
            F = A.filter fun a => ∃ b, b ∉ A ∧ G.Adj a b := ⟨_, rfl⟩
        have hT_mem : ∀ a, a ∈ T ↔ a ∈ A ∧ ∃ b, b ∉ A ∧ G.Adj a b := fun a => by
          rw [hTdef, Finset.mem_filter]
        have hTcard : T.card ≤ 2 + 1 := by
          refine (Finset.card_le_card (t := ({x, y} : Finset V) ∪ _) ?_).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two hTerm))
          intro a ha
          obtain ⟨haA, hEx⟩ := (hT_mem a).mp ha
          by_cases hxy : a ∈ ({x, y} : Finset V)
          · exact Finset.mem_union_left _ hxy
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, hxy⟩, hEx⟩)
        -- by toughness, a member that meets the complement of `A` and misses some vertex
        -- contains at least two of them
        have hTwo : ∀ K ∈ fam, ∀ d ∈ K, d ∉ A → ∀ z, z ∉ K →
            ¬ (T.filter fun a => a ∈ K).card ≤ 1 := by
          intro K hK d hd hdA z hzK hP
          refine hTough.not_separated (D := K \ A) (P := T.filter fun a => a ∈ K)
            ⟨d, Finset.mem_sdiff.mpr ⟨hd, hdA⟩⟩ ?_ hP (z := z)
            (fun h => hzK (Finset.mem_sdiff.mp h).1)
            (fun h => hzK (Finset.mem_filter.mp h).2) ?_
          · exact Finset.disjoint_left.mpr fun v hv hv' =>
              (Finset.mem_sdiff.mp hv).2 ((hT_mem v).mp (Finset.mem_filter.mp hv').1).1
          · intro u hu v hAdj
            obtain ⟨huK, huA⟩ := Finset.mem_sdiff.mp hu
            have hvK := hOutNbr K hK u huK huA v hAdj
            by_cases hvA : v ∈ A
            · exact Or.inr (Finset.mem_filter.mpr
                ⟨(hT_mem v).mpr ⟨hvA, u, huA, hAdj.symm⟩, hvK⟩)
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvK, hvA⟩)
        -- the whole complement of `A` lies in one member
        have hOutside : ∀ b, b ∉ A → b ∈ C₀ := by
          intro b₁ hb₁A
          by_contra hb₁C
          obtain ⟨L, hL, hb₁L⟩ := hCover b₁ fun h => hb₁A (hCutA b₁ h)
          have hDisj : Disjoint C₀ L :=
            hFam.disjoint C₀ hC₀ L hL fun h => hb₁C (by rw [h]; exact hb₁L)
          have hb₀L : b₀ ∉ L := fun h => Finset.disjoint_left.mp hDisj hb₀C₀ h
          have hSplit : (T.filter fun a => a ∈ C₀).card
              + (T.filter fun a => ¬ a ∈ C₀).card = T.card :=
            Finset.card_filter_add_card_filter_not _
          have hLle : (T.filter fun a => a ∈ L).card
              ≤ (T.filter fun a => ¬ a ∈ C₀).card := by
            apply Finset.card_le_card
            intro a ha
            obtain ⟨haT, haL⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr
              ⟨haT, fun haC => Finset.disjoint_left.mp hDisj haC haL⟩
          have hC₀two := hTwo C₀ hC₀ b₀ hb₀C₀ hb₀A b₁ hb₁C
          have hLtwo := hTwo L hL b₁ hb₁L hb₁A b₀ hb₀L
          omega
        have ha₀C₀ : a₀ ∈ C₀ := by
          have ha₀Cut : a₀ ∉ cut := by
            intro h
            have hmem : a₀ ∈ TS := (hTS_mem a₀).mpr ⟨h, ha₀A, b₀, hb₀A, hAdj₀⟩
            rw [hTSe] at hmem
            exact Finset.notMem_empty _ hmem
          rcases hCross C₀ hC₀ b₀ hb₀C₀ a₀ hAdj₀.symm with h | h | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact h
          · exact absurd h ha₀Cut
          · exact absurd (by rw [h1]; exact hxA) hb₀A
          · exact absurd (by rw [h1]; exact hyA) hb₀A
        refine card_le_of_charge hr hReg hFam.disjoint x y fun K hK => ?_
        by_cases hKC : K = C₀
        · rw [hKC]
          have hWne : (A \ C₀).Nonempty :=
            ⟨s₀, Finset.mem_sdiff.mpr ⟨hs₀A, fun h => hFam.not_mem_cut C₀ hC₀ s₀ h hs₀cut⟩⟩
          have hWss : A \ C₀ ⊂ A :=
            ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ha₀A)).2 ha₀C₀⟩
          have hge : r ≤ (G.interedges (A \ C₀) (A \ C₀)ᶜ).card := hAmin _ hWne hWss
          have hSub : G.interedges (A \ C₀) (A \ C₀)ᶜ ⊆
              (((outPairs G cut).filter fun pr => pr.2 ∈ C₀)
                ∪ ((({x} : Finset V).filter fun z => z ∈ C₀).image fun z => (y, z)))
                ∪ ((({y} : Finset V).filter fun z => z ∈ C₀).image fun z => (x, z)) := by
            rintro ⟨u, v⟩ huv
            obtain ⟨hu, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp huv
            obtain ⟨huA, huC⟩ := Finset.mem_sdiff.mp hu
            rw [Finset.mem_compl] at hv
            have hvC : v ∈ C₀ := by
              by_cases hvA : v ∈ A
              · by_contra h
                exact hv (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
              · exact hOutside v hvA
            by_cases huCut : u ∈ cut
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨mem_outPairs.mpr ⟨huCut, hAdj⟩, hvC⟩))
            · rcases hCross C₀ hC₀ v hvC u hAdj.symm with h | h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
              · exact absurd h huC
              · exact absurd h huCut
              · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr h1, hvC⟩, ?_⟩))
                rw [h2']
              · refine Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr h1, hvC⟩, ?_⟩)
                rw [h2']
          exact hge.trans ((Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans
              (Nat.add_le_add le_rfl Finset.card_image_le)) Finset.card_image_le)))
        · have hKA : K ⊆ A := by
            intro v hvK
            by_contra hvA
            exact hKC (hFam.eq_of_mem hK hC₀ hvK (hOutside v hvA))
          have hKss : K ⊂ A :=
            ⟨hKA, fun h => hFam.not_mem_cut K hK s₀ (h hs₀A) hs₀cut⟩
          have hge : r ≤ (G.interedges K Kᶜ).card := hAmin K (hFam.nonempty K hK) hKss
          have hSub : G.interedges K Kᶜ ⊆
              (((outPairs G cut).filter fun pr => pr.2 ∈ K).image Prod.swap
                ∪ ((({x} : Finset V).filter fun z => z ∈ K).image fun z => (z, y)))
                ∪ ((({y} : Finset V).filter fun z => z ∈ K).image fun z => (z, x)) := by
            rintro ⟨u, v⟩ huv
            obtain ⟨hu, hv, hAdj⟩ := G.mk_mem_interedges_iff.mp huv
            rw [Finset.mem_compl] at hv
            rcases hCross K hK u hu v hAdj with h | h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact absurd h hv
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨(v, u), Finset.mem_filter.mpr ⟨mem_outPairs.mpr ⟨h, hAdj.symm⟩, hu⟩, rfl⟩))
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr h1, hu⟩, ?_⟩))
              rw [h2']
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr h1, hu⟩, ?_⟩)
              rw [h2']
          exact hge.trans ((Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans
              (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
              Finset.card_image_le)))
    -- totals
    have hCutCard : (cut ∩ A).card + (cut \ A).card = cut.card :=
      Finset.card_inter_add_card_sdiff cut A
    have hmul1 : r * typeA.card ≤ r * (cut ∩ A).card + (boundaryCard G A + 2) := by omega
    have hAle1 : typeA.card ≤ (cut ∩ A).card + 1 :=
      le_succ_of_mul_le_mul_add (by omega) hmul1
    by_cases hTSe : TS = ∅
    · by_cases hSB : cut \ A = ∅
      · exact hCase3 hSB hTSe
      · have hSBpos : 1 ≤ (cut \ A).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSB)
        have hTS0 : TS.card = 0 := by rw [hTSe, Finset.card_empty]
        rcases hBcount with h | h
        · have hB0 : typeB.card = 0 := by rw [h, Finset.card_empty]
          omega
        · omega
    · have hT1 := hTSpos (Finset.nonempty_iff_ne_empty.mpr hTSe)
      have hmulT : r * typeA.card ≤ r * (cut ∩ A).card + boundaryCard G A := by omega
      have hAle : typeA.card ≤ (cut ∩ A).card := le_of_mul_le_mul_add hAk hmulT
      rcases hBcount with h | h
      · have hB0 : typeB.card = 0 := by rw [h, Finset.card_empty]
        omega
      · omega

/-- **Atom theorem.** Let `G` be `r`-regular with `r ≥ 3` and unit-tough, let `A` be any atom,
and let `x`, `y` be vertices of `A` such that at most one other vertex of `A` has a neighbour
outside `A`. Then deleting the edge `xy` leaves a unit-tough graph. -/
theorem isUnitTough_deleteEdges_of_atom {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 3 ≤ r) (hReg : G.IsRegularOfDegree r) (hTough : IsUnitTough G) {A : Finset V}
    (hAtom : IsAtom G r A) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hTerm : ((A \ {x, y}).filter fun a => ∃ b, b ∉ A ∧ G.Adj a b).card ≤ 1) :
    IsUnitTough (G.deleteEdges {s(x, y)}) := by
  apply isUnitTough_of_forall_isClosedFamily
  intro cut fam hFam hCover h2
  exact closedFamily_card_le_of_atom hr hReg hTough hAtom hx hy hTerm hFam hCover h2

/-! ## Atoms with two boundary edges -/

/-- **Case 2.** If a vertex set `A` of a unit-tough `r`-regular graph, `r ≥ 3`, has exactly two
boundary edges while each of its nonempty proper subsets has at least `r`, then some edge with
both ends in `A` can be deleted without destroying unit-toughness. -/
theorem exists_edge_deleteEdges_isUnitTough_of_two_edge_atom {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hReg : G.IsRegularOfDegree r)
    (hTough : IsUnitTough G) {A : Finset V} (hA : A.Nonempty) (hBd : boundaryCard G A = 2)
    (hAtom : ∀ X : Finset V, X.Nonempty → X ⊂ A → r ≤ boundaryCard G X) :
    ∃ x ∈ A, ∃ y ∈ A, G.Adj x y ∧ IsUnitTough (G.deleteEdges {s(x, y)}) := by
  obtain ⟨⟨p, p'⟩, ⟨q, q'⟩, -, hEq⟩ := Finset.card_eq_two.mp hBd
  have hpp : (p, p') ∈ G.interedges A Aᶜ := by
    rw [hEq]
    exact Finset.mem_insert_self _ _
  obtain ⟨hpA, -, -⟩ := G.mk_mem_interedges_iff.mp hpp
  -- `p` has a neighbour inside `A`
  obtain ⟨u, hpu, huA⟩ : ∃ u, G.Adj p u ∧ u ∈ A := by
    by_contra hno
    have hsub : G.neighborFinset p ⊆ {p', q'} := by
      intro z hz
      have hAdj := (G.mem_neighborFinset p z).mp hz
      have hzA : z ∉ A := fun h => hno ⟨z, hAdj, h⟩
      have hmem : (p, z) ∈ G.interedges A Aᶜ :=
        G.mk_mem_interedges_iff.mpr ⟨hpA, Finset.mem_compl.mpr hzA, hAdj⟩
      rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Prod.mk.inj h).2)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.mk.inj h).2)
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    have hdeg : (G.neighborFinset p).card = r := hReg.degree_eq p
    omega
  have hIsAtom : IsAtom G r A := ⟨hA, by omega, hAtom⟩
  -- besides `p`, only `q` can have a neighbour outside `A`
  have hTerm : ((A \ {p, u}).filter fun a => ∃ b, b ∉ A ∧ G.Adj a b).card ≤ 1 := by
    refine (Finset.card_le_card (t := {q}) ?_).trans (le_of_eq (Finset.card_singleton q))
    intro a ha
    obtain ⟨haMem, b, hbA, hAdj⟩ := Finset.mem_filter.mp ha
    obtain ⟨haA, haNot⟩ := Finset.mem_sdiff.mp haMem
    have hmem : (a, b) ∈ G.interedges A Aᶜ :=
      G.mk_mem_interedges_iff.mpr ⟨haA, Finset.mem_compl.mpr hbA, hAdj⟩
    rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact absurd (Finset.mem_insert.mpr (Or.inl (Prod.mk.inj h).1)) haNot
    · exact Finset.mem_singleton.mpr (Prod.mk.inj h).1
  exact ⟨p, hpA, u, huA, hpu,
    isUnitTough_deleteEdges_of_atom hr hReg hTough hIsAtom hpA huA hTerm⟩

/-! ## Regular graphs without edge cuts of intermediate size -/

/-- **Theorem 1.** A unit-tough `r`-regular graph with `r ≥ 3` and no vertex set with more than
two and fewer than `r` boundary edges has an edge whose deletion keeps it unit-tough. -/
theorem exists_edge_deleteEdges_isUnitTough_of_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {r : ℕ} (hr : 3 ≤ r) (hReg : G.IsRegularOfDegree r) (hTough : IsUnitTough G)
    (hNoMid : ∀ X : Finset V, ¬ (2 < boundaryCard G X ∧ boundaryCard G X < r)) :
    ∃ e ∈ G.edgeSet, IsUnitTough (G.deleteEdges {e}) := by
  by_cases hAll : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → r ≤ boundaryCard G X
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hdeg : (G.neighborFinset v).card = r := hReg.degree_eq v
    obtain ⟨w, hw⟩ : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
    have hAdj : s(v, w) ∈ G.edgeSet := G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)
    exact ⟨s(v, w), hAdj, isUnitTough_deleteEdges_of_no_small_cut hr hReg hAll _ hAdj⟩
  · have hNonempty : ((Finset.univ : Finset (Finset V)).filter fun X =>
        X.Nonempty ∧ X ≠ Finset.univ ∧ boundaryCard G X < r).Nonempty := by
      by_contra hE
      refine hAll fun X hXne hXuniv => ?_
      by_contra hlt
      exact hE ⟨X, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hXne, hXuniv, Nat.lt_of_not_le hlt⟩⟩
    obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image _ Finset.card hNonempty
    obtain ⟨-, hAne, hAuniv, hAlt⟩ := Finset.mem_filter.mp hAmem
    have hA2 : 2 ≤ boundaryCard G A := two_le_boundaryCard hr hReg hTough hAne hAuniv
    have hAeq : boundaryCard G A = 2 := by
      have hMid := hNoMid A
      omega
    have hAtomA : ∀ X : Finset V, X.Nonempty → X ⊂ A → r ≤ boundaryCard G X := by
      intro X hXne hXss
      by_contra hlt
      have hXuniv : X ≠ Finset.univ := by
        intro h
        rw [h] at hXss
        exact hXss.2 (Finset.subset_univ A)
      have hXmem : X ∈ (Finset.univ : Finset (Finset V)).filter fun X =>
          X.Nonempty ∧ X ≠ Finset.univ ∧ boundaryCard G X < r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXne, hXuniv, Nat.lt_of_not_le hlt⟩
      have hle := hAmin X hXmem
      have hlt' := Finset.card_lt_card hXss
      omega
    obtain ⟨x, -, y, -, hAdj, hT⟩ :=
      exists_edge_deleteEdges_isUnitTough_of_two_edge_atom hr hReg hTough hAne hAeq hAtomA
    exact ⟨s(x, y), G.mem_edgeSet.mpr hAdj, hT⟩

/-- A regular graph of degree `r ≥ 3` without a vertex set with more than two and fewer than `r`
boundary edges is not minimally unit-tough. -/
theorem not_isMinimallyUnitTough_of_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {r : ℕ} (hr : 3 ≤ r) (hReg : G.IsRegularOfDegree r)
    (hNoMid : ∀ X : Finset V, ¬ (2 < boundaryCard G X ∧ boundaryCard G X < r)) :
    ¬ IsMinimallyUnitTough G := by
  rintro ⟨hTough, hAll⟩
  obtain ⟨e, he, hT⟩ := exists_edge_deleteEdges_isUnitTough_of_regular hr hReg hTough hNoMid
  exact hAll e he hT

/-! ## Parity of the boundary and the cubic and 4-regular cases -/

lemma boundaryCard_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    boundaryCard G X = ∑ x ∈ X, (G.neighborFinset x \ X).card := by
  have hEq : G.interedges X Xᶜ =
      X.biUnion fun x => (G.neighborFinset x \ X).image fun y => (x, y) := by
    ext ⟨a, b⟩
    rw [G.mk_mem_interedges_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨ha, hb, hAdj⟩
      exact ⟨a, ha, Finset.mem_image.mpr ⟨b, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset a b).mpr hAdj, Finset.mem_compl.mp hb⟩, rfl⟩⟩
    · rintro ⟨x, hx, hmem⟩
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
      rw [← h1, ← h2]
      exact ⟨hx, Finset.mem_compl.mpr hy2, (G.mem_neighborFinset x y).mp hy1⟩
  unfold boundaryCard
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective x)
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro pr h1 h2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h2
    rw [← hb] at ha
    exact hxy (Prod.mk.inj ha).1

/-- The number of ordered adjacent pairs inside a vertex set is even. -/
lemma even_sum_card_neighborFinset_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Even (∑ x ∈ X, (G.neighborFinset x ∩ X).card) := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert a X ha ih =>
    have hSelf : G.neighborFinset a ∩ insert a X = G.neighborFinset a ∩ X :=
      Finset.inter_insert_of_notMem fun h => G.irrefl ((G.mem_neighborFinset a a).mp h)
    have hOther : ∀ x ∈ X, (G.neighborFinset x ∩ insert a X).card
        = (G.neighborFinset x ∩ X).card + (if G.Adj a x then 1 else 0) := by
      intro x _
      by_cases hAdj : G.Adj a x
      · have hIte : (if G.Adj a x then 1 else 0 : ℕ) = 1 := by simp only [hAdj, ↓reduceIte]
        rw [hIte, Finset.inter_insert_of_mem ((G.mem_neighborFinset x a).mpr hAdj.symm),
          Finset.card_insert_of_notMem fun h => ha (Finset.mem_inter.mp h).2]
      · have hIte : (if G.Adj a x then 1 else 0 : ℕ) = 0 := by simp only [hAdj, ↓reduceIte]
        rw [hIte, Finset.inter_insert_of_notMem fun h =>
          hAdj ((G.mem_neighborFinset x a).mp h).symm, Nat.add_zero]
    have hCount : ∑ x ∈ X, (if G.Adj a x then 1 else 0) = (G.neighborFinset a ∩ X).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      rw [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
      exact and_comm
    rw [Finset.sum_insert ha, hSelf, Finset.sum_congr rfl hOther, Finset.sum_add_distrib,
      hCount]
    obtain ⟨k, hk⟩ := ih
    exact ⟨(G.neighborFinset a ∩ X).card + k, by omega⟩

/-- In a regular graph of even degree every vertex set has an even number of boundary edges. -/
lemma even_boundaryCard_of_even_degree {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : G.IsRegularOfDegree r) (hEven : Even r) (X : Finset V) :
    Even (boundaryCard G X) := by
  have hSum : boundaryCard G X + ∑ x ∈ X, (G.neighborFinset x ∩ X).card = r * X.card := by
    rw [boundaryCard_eq_sum, ← Finset.sum_add_distrib]
    calc ∑ x ∈ X, ((G.neighborFinset x \ X).card + (G.neighborFinset x ∩ X).card)
        = ∑ _x ∈ X, r := Finset.sum_congr rfl fun x _ => by
          rw [Finset.card_sdiff_add_card_inter]
          exact hReg.degree_eq x
      _ = r * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hTotal : Even (boundaryCard G X + ∑ x ∈ X, (G.neighborFinset x ∩ X).card) := by
    rw [hSum]
    exact hEven.mul_right _
  exact (Nat.even_add.mp hTotal).mpr (even_sum_card_neighborFinset_inter G X)

/-- No cubic graph is minimally unit-tough. -/
theorem not_isMinimallyUnitTough_of_isRegularOfDegree_three {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hReg : G.IsRegularOfDegree 3) :
    ¬ IsMinimallyUnitTough G :=
  not_isMinimallyUnitTough_of_regular le_rfl hReg fun X h => by omega

/-- No 4-regular graph is minimally unit-tough. -/
theorem not_isMinimallyUnitTough_of_isRegularOfDegree_four {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hReg : G.IsRegularOfDegree 4) :
    ¬ IsMinimallyUnitTough G :=
  not_isMinimallyUnitTough_of_regular (by omega) hReg fun X h => by
    obtain ⟨k, hk⟩ := even_boundaryCard_of_even_degree hReg ⟨2, rfl⟩ X
    omega

/-! ## Kriesell's conjecture for regular graphs of degree at most four -/

/-- A regular graph of degree at most one on at least three vertices is not unit-tough. -/
lemma not_isUnitTough_of_regular_of_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : G.IsRegularOfDegree r) (hr : r ≤ 1) (hCard : 3 ≤ Fintype.card V) :
    ¬ IsUnitTough G := by
  intro hTough
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdegv : (G.neighborFinset v).card = r := hReg.degree_eq v
  have hXcard : (insert v (G.neighborFinset v)).card ≤ 2 :=
    (Finset.card_insert_le v (G.neighborFinset v)).trans (by omega)
  have hXc : (insert v (G.neighborFinset v))ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    omega
  refine hTough.not_closed ⟨v, Finset.mem_insert_self _ _⟩ hXc fun x hx y hAdj => ?_
  rcases Finset.mem_insert.mp hx with hxv | hxN
  · rw [hxv] at hAdj
    exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hAdj)
  · have hxv : G.Adj x v := ((G.mem_neighborFinset v x).mp hxN).symm
    have hdeg : (G.neighborFinset x).card = r := hReg.degree_eq x
    have hyv : y = v := Finset.card_le_one.mp (by omega) y
      ((G.mem_neighborFinset x y).mpr hAdj) v ((G.mem_neighborFinset x v).mpr hxv)
    rw [hyv]
    exact Finset.mem_insert_self _ _

/-- **Kriesell's conjecture for regular graphs of degree at most four.** A minimally unit-tough
regular graph of degree at most four on at least three vertices has minimum degree two. -/
theorem minDegree_eq_two_of_regular_of_isMinimallyUnitTough {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hReg : G.IsRegularOfDegree r) (hr : r ≤ 4)
    (hCard : 3 ≤ Fintype.card V) (hMin : IsMinimallyUnitTough G) : G.minDegree = 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hr2 : r = 2 := by
    by_contra hne
    have hCases : r ≤ 1 ∨ r = 3 ∨ r = 4 := by omega
    rcases hCases with h | h | h
    · exact not_isUnitTough_of_regular_of_le_one hReg h hCard hMin.1
    · rw [h] at hReg
      exact not_isMinimallyUnitTough_of_isRegularOfDegree_three hReg hMin
    · rw [h] at hReg
      exact not_isMinimallyUnitTough_of_isRegularOfDegree_four hReg hMin
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv, hReg.degree_eq v, hr2]

/-- A minimally unit-tough regular graph on at least three vertices has degree two, or it has
degree at least five and a vertex set with more than two and fewer than `r` boundary edges. -/
theorem regular_isMinimallyUnitTough_dichotomy {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : G.IsRegularOfDegree r) (hCard : 3 ≤ Fintype.card V)
    (hMin : IsMinimallyUnitTough G) :
    r = 2 ∨ (5 ≤ r ∧ ∃ X : Finset V, 2 < boundaryCard G X ∧ boundaryCard G X < r) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hr1 : r ≤ 1
  · exact absurd hMin.1 (not_isUnitTough_of_regular_of_le_one hReg hr1 hCard)
  by_cases hr2 : r = 2
  · exact Or.inl hr2
  right
  have hr3 : 3 ≤ r := by omega
  have hEx : ∃ X : Finset V, 2 < boundaryCard G X ∧ boundaryCard G X < r := by
    by_contra hno
    exact not_isMinimallyUnitTough_of_regular hr3 hReg (fun X h => hno ⟨X, h⟩) hMin
  refine ⟨?_, hEx⟩
  by_contra hlt
  have hCases : r = 3 ∨ r = 4 := by omega
  rcases hCases with h | h
  · rw [h] at hReg
    exact not_isMinimallyUnitTough_of_isRegularOfDegree_three hReg hMin
  · rw [h] at hReg
    exact not_isMinimallyUnitTough_of_isRegularOfDegree_four hReg hMin

end KriesellMinimallyTough
