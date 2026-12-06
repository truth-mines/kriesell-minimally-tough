module

public import KriesellMinimallyTough.CornerElimination

/-!
# Universal Minimum-Degree Bound for Minimally Unit-Tough Graphs

This module assembles the complete proof that every minimally unit-tough finite simple graph `G`
on `n ≥ 1` vertices satisfies

  `100 * G.minDegree < 33 * Fintype.card V + 600`

(equivalently `(G.minDegree : ℚ) < (33 / 100 : ℚ) * Fintype.card V + 6`), strictly improving the
Katona–Soltész–Varga universal upper bound `n / 3 + 1` for every `n > 1500`.
-/

set_option autoImplicit false

@[expose] public section

namespace KriesellMinimallyTough

open SimpleGraph

section UniversalBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal Minimum-Degree Upper Bound (uniform degree lower-bound form):**
If `G` is a minimally unit-tough finite simple graph on a nonempty vertex set and every vertex
has degree at least `degBound`, then `100 * degBound < 33 * Fintype.card V + 600`. -/
theorem minimally_unit_tough_deg_bound [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {degBound : ℕ}
    (hMin : IsMinimallyUnitTough G)
    (hDeg : ∀ w : V, degBound ≤ G.degree w) :
    100 * degBound < 33 * Fintype.card V + 600 := by
  by_cases hSmallCard : Fintype.card V ≤ 299
  · have hKsv := minimally_unit_tough_triple_deg_bound hMin hDeg
    omega
  · by_contra hNot
    push Not at hNot
    have hCardLarge : 300 ≤ Fintype.card V := by omega
    obtain ⟨u⟩ := ‹Nonempty V›
    have hDegPos : 1 ≤ G.degree u := by
      have hDu := hDeg u
      omega
    have hNbrNe : (G.neighborFinset u).Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree u]
      exact hDegPos
    rcases hNbrNe with ⟨v, hv⟩
    have hAdj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    obtain ⟨cut, hCrit⟩ := exists_critical_cut (by omega) hMin hAdj
    have hDegRat : (33 / 100 : ℚ) * (Fintype.card V : ℚ) + 6 ≤ (degBound : ℚ) := by
      have hQ : 33 * (Fintype.card V : ℚ) + 600 ≤ 100 * (degBound : ℚ) := by exact_mod_cast hNot
      linarith
    have hBounds :=
      cut_counting_bounds hMin hDeg le_rfl (by norm_num) (by norm_num) hDegRat hAdj hCrit
    by_cases hLow : (cut.card : ℚ) / (Fintype.card V : ℚ) < (43 / 125 : ℚ)
    · exact absurd_low_beta_corner hMin hDeg hCardLarge hNot hCrit hBounds hLow
    · by_cases hHigh : (123 / 250 : ℚ) < (cut.card : ℚ) / (Fintype.card V : ℚ)
      · exact absurd_high_beta_corner hMin hDeg hCardLarge hNot hCrit hBounds hHigh
      · exact not_beta_in_central_interval hBounds ⟨le_of_not_gt hLow, le_of_not_gt hHigh⟩

/-- **Universal Minimum-Degree Upper Bound (`minDegree` integer form):**
Every minimally unit-tough finite simple graph on a nonempty vertex set satisfies
`100 * G.minDegree < 33 * Fintype.card V + 600`. -/
theorem minimally_unit_tough_minDegree_lt [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hMin : IsMinimallyUnitTough G) :
    100 * G.minDegree < 33 * Fintype.card V + 600 :=
  minimally_unit_tough_deg_bound hMin G.minDegree_le_degree

/-- **Universal Minimum-Degree Upper Bound (`minDegree` rational form):**
Every minimally unit-tough finite simple graph on a nonempty vertex set satisfies
`(G.minDegree : ℚ) < (33 / 100 : ℚ) * Fintype.card V + 6`. -/
theorem minimally_unit_tough_minDegree_lt_rat [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hMin : IsMinimallyUnitTough G) :
    (G.minDegree : ℚ) < (33 / 100 : ℚ) * (Fintype.card V : ℚ) + 6 := by
  have hNat := minimally_unit_tough_minDegree_lt hMin
  have hQ : 100 * (G.minDegree : ℚ) < 33 * (Fintype.card V : ℚ) + 600 := by exact_mod_cast hNat
  linarith

/-- **Strict Asymptotic Improvement over Katona–Soltész–Varga (`n / 3 + 1`):**
For every `n > 1500`, `(33 / 100) * n + 6 < n / 3 + 1`. -/
theorem minimally_unit_tough_strictly_improves_ksv (n : ℕ) (hLarge : 1500 < n) :
    (33 / 100 : ℚ) * (n : ℚ) + 6 < (n : ℚ) / 3 + 1 := by
  have hQ : (1500 : ℚ) < (n : ℚ) := by exact_mod_cast hLarge
  linarith

end UniversalBound

end KriesellMinimallyTough
