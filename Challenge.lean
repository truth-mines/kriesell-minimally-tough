module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs

/-!
# Minimum-Degree Bound and Regular-Graph Dichotomy for Minimally 1-Tough Graphs

Kriesell's Conjecture (2003) predicts that every minimally 1-tough finite simple graph has a vertex
of degree 2. Katona, Soltész, and Varga (*Discrete Mathematics* 341 (2018), `arXiv:1604.02746v2`,
Theorem 1.7) established the universal upper bound `δ(G) ≤ n / 3 + 1` for every minimally 1-tough
graph on `n` vertices.

This challenge states two unconditional results toward Kriesell's Conjecture for edge-minimal
1-tough finite simple graphs (`IsMinimallyUnitTough`, which strictly contains the classical
`τ(G) = 1` class, differing only on `K₀, K₁, K₂, K₃`, with `K₀` excluded by every theorem):

1. **Universal minimum-degree upper bound** (`minimally_unit_tough_minDegree_lt`,
   `minimally_unit_tough_minDegree_lt_rat`): every nonempty minimally unit-tough finite simple
   graph satisfies `100 * G.minDegree < 33 * Fintype.card V + 600` (equivalently
   `δ(G) < (33/100) n + 6`), strictly lowering the universal asymptotic slope from `1/3` to
   `33/100` (strictly below the real bound `n / 3 + 1` for all `n > 1500`, and strictly improving
   the implied integer upper bound `⌊n / 3⌋ + 1` at `n = 1500` and for all `n ≥ 1800`).
2. **Kriesell's Conjecture for regular graphs of degree at most 4 and structural dichotomy**
   (`not_isMinimallyUnitTough_of_isRegularOfDegree_three`,
   `not_isMinimallyUnitTough_of_isRegularOfDegree_four`,
   `minDegree_eq_two_of_regular_of_isMinimallyUnitTough`,
   `regular_isMinimallyUnitTough_dichotomy`): no cubic graph and no 4-regular graph is minimally
   unit-tough, every minimally unit-tough regular graph of degree at most 4 on at least 3 vertices
   has minimum degree 2, and any minimally unit-tough regular graph on at least 3 vertices either
   has degree 2 or has degree `r ≥ 5` with a vertex subset `X` satisfying `2 < boundaryCard G X < r`.

Kriesell's Conjecture remains open in general, including for regular graphs of degree `r ≥ 5`.
-/

set_option autoImplicit false

@[expose] public section

namespace KriesellMinimallyTough

open SimpleGraph

section CoreDefs

variable {V : Type*}

/-- Number of connected components of `G` after deleting the vertex finset `cut`. -/
noncomputable def compCount (G : SimpleGraph V) (cut : Finset V) : ℕ :=
  Nat.card (G.induce {v : V | v ∉ cut}).ConnectedComponent

/-- A finite simple graph is unit-tough if every vertex cut leaving at least two components has
cardinality at least the resulting number of components. -/
def IsUnitTough (G : SimpleGraph V) : Prop :=
  ∀ cut : Finset V, 2 ≤ compCount G cut → compCount G cut ≤ cut.card

/-- A finite simple graph is minimally unit-tough if it is unit-tough and deleting any edge
destroys unit-toughness. -/
def IsMinimallyUnitTough (G : SimpleGraph V) : Prop :=
  IsUnitTough G ∧ ∀ e ∈ G.edgeSet, ¬ IsUnitTough (G.deleteEdges {e})

/-- Number of edges of `G` with exactly one end in `X`, counted as ordered pairs `(x, y)` with
`x ∈ X`, `y ∉ X` and `x` adjacent to `y`. -/
def boundaryCard [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : ℕ :=
  (G.interedges X Xᶜ).card

end CoreDefs

section HeadlineTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal Minimum-Degree Upper Bound (`minDegree` integer form):**
Every minimally unit-tough finite simple graph on a nonempty vertex set satisfies
`100 * G.minDegree < 33 * Fintype.card V + 600`. -/
theorem minimally_unit_tough_minDegree_lt [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hMin : IsMinimallyUnitTough G) :
    100 * G.minDegree < 33 * Fintype.card V + 600 := by
  sorry

/-- **Universal Minimum-Degree Upper Bound (`minDegree` rational form):**
Every minimally unit-tough finite simple graph on a nonempty vertex set satisfies
`(G.minDegree : ℚ) < (33 / 100 : ℚ) * Fintype.card V + 6`. -/
theorem minimally_unit_tough_minDegree_lt_rat [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hMin : IsMinimallyUnitTough G) :
    (G.minDegree : ℚ) < (33 / 100 : ℚ) * (Fintype.card V : ℚ) + 6 := by
  sorry

/-- No cubic graph is minimally unit-tough. -/
theorem not_isMinimallyUnitTough_of_isRegularOfDegree_three {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hReg : G.IsRegularOfDegree 3) :
    ¬ IsMinimallyUnitTough G := by
  sorry

/-- No 4-regular graph is minimally unit-tough. -/
theorem not_isMinimallyUnitTough_of_isRegularOfDegree_four {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hReg : G.IsRegularOfDegree 4) :
    ¬ IsMinimallyUnitTough G := by
  sorry

/-- **Kriesell's conjecture for regular graphs of degree at most four.** A minimally unit-tough
regular graph of degree at most four on at least three vertices has minimum degree two. -/
theorem minDegree_eq_two_of_regular_of_isMinimallyUnitTough {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hReg : G.IsRegularOfDegree r) (hr : r ≤ 4)
    (hCard : 3 ≤ Fintype.card V) (hMin : IsMinimallyUnitTough G) : G.minDegree = 2 := by
  sorry

/-- A minimally unit-tough regular graph on at least three vertices has degree two, or it has
degree at least five and a vertex set with more than two and fewer than `r` boundary edges. -/
theorem regular_isMinimallyUnitTough_dichotomy {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : G.IsRegularOfDegree r) (hCard : 3 ≤ Fintype.card V)
    (hMin : IsMinimallyUnitTough G) :
    r = 2 ∨ (5 ≤ r ∧ ∃ X : Finset V, 2 < boundaryCard G X ∧ boundaryCard G X < r) := by
  sorry

end HeadlineTheorems

end KriesellMinimallyTough
