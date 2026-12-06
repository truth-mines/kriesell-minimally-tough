module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs

/-!
# Shared Core Definitions for Minimally 1-Tough Graphs

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end KriesellMinimallyTough
