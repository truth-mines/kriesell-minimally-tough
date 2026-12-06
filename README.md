# Minimum-Degree Bound and Regular-Graph Dichotomy for Minimally 1-Tough Graphs (Lean 4)

A standalone Lean 4.35.0 formalization over Mathlib proving two unconditional results toward
**Kriesell's Conjecture** (2003) that every minimally 1-tough finite simple graph has a vertex of
degree 2:

1. **Universal sub-$1/3$ minimum-degree upper bound:** every nonempty minimally unit-tough finite
   simple graph $G$ satisfies
   $$100\,\delta(G) < 33\,|V(G)| + 600 \qquad\left(\delta(G) < \frac{33}{100}|V(G)| + 6\right),$$
   strictly lowering the universal asymptotic slope of Katona, Soltész, and Varga
   (*Discrete Mathematics* 341 (2018), Theorem 1.7: $\delta(G) \le |V(G)|/3 + 1$) from $1/3$ to
   $33/100$ and improving $|V(G)|/3 + 1$ for every $|V(G)| > 1500$, with no girth, claw-free, or
   forbidden-subgraph hypotheses.
2. **Kriesell's Conjecture for regular graphs of degree $\le 4$ and atom-cut dichotomy:** no cubic
   graph and no 4-regular graph is minimally unit-tough, every minimally unit-tough regular graph of
   degree at most 4 on at least 3 vertices has minimum degree 2, and every minimally unit-tough
   regular graph on at least 3 vertices either has degree 2 or has degree $r \ge 5$ and a vertex
   subset $X$ with $2 < |\partial_G(X)| < r$.

Kriesell's Conjecture remains open in general, including for regular graphs of degree $r \ge 5$.

## Headline theorems (`Challenge.lean`)

All six headline theorems are listed in `comparator.json` and checked against `Solution.lean` by
Palomar Comparator:

| Theorem | Statement |
| :--- | :--- |
| `KriesellMinimallyTough.minimally_unit_tough_minDegree_lt` | `100 * G.minDegree < 33 * Fintype.card V + 600` |
| `KriesellMinimallyTough.minimally_unit_tough_minDegree_lt_rat` | `(G.minDegree : ℚ) < (33 / 100 : ℚ) * Fintype.card V + 6` |
| `KriesellMinimallyTough.not_isMinimallyUnitTough_of_isRegularOfDegree_three` | No 3-regular graph on a nonempty vertex set is minimally unit-tough |
| `KriesellMinimallyTough.not_isMinimallyUnitTough_of_isRegularOfDegree_four` | No 4-regular graph on a nonempty vertex set is minimally unit-tough |
| `KriesellMinimallyTough.minDegree_eq_two_of_regular_of_isMinimallyUnitTough` | Every minimally unit-tough regular graph of degree `r ≤ 4` on `≥ 3` vertices has `G.minDegree = 2` |
| `KriesellMinimallyTough.regular_isMinimallyUnitTough_dichotomy` | Every minimally unit-tough regular graph on `≥ 3` vertices has `r = 2` or `5 ≤ r` with `∃ X, 2 < boundaryCard G X ∧ boundaryCard G X < r` |

### Definition convention (`IsMinimallyUnitTough`)

`IsMinimallyUnitTough G` requires `G` to be 1-tough (`IsUnitTough G`) and every single-edge
deletion `G.deleteEdges {e}` to fail `IsUnitTough`. Katona, Soltész, and Varga additionally require
exact toughness $\tau(G) = 1$, which excludes only $K_1, K_2, K_3$ (complete graphs have
$\tau = \infty$, while $K_n$ for $n \ge 4$ stays 1-tough after deleting any edge, and
non-complete graphs with $\tau > 1$ cannot lose 1-toughness upon deleting a single edge). Thus
`IsMinimallyUnitTough` strictly contains the $\tau(G) = 1$ class, so all bounds and non-existence
theorems proved here hold unconditionally for Katona–Soltész–Varga minimally 1-tough graphs.

## Module layout

- `Challenge.lean` — self-contained challenge statements (`sorry`-stubbed for Palomar Comparator).
- `KriesellMinimallyTough/ChallengeDefs.lean` — shared core definitions (`compCount`,
  `IsUnitTough`, `IsMinimallyUnitTough`, `boundaryCard`), byte-identical with `Challenge.lean`.
- `KriesellMinimallyTough/Defs.lean` — component-counting lemmas, critical-cut existence, and
  open-neighborhood bounds.
- `KriesellMinimallyTough/CutSizeBound.lean` — universal critical-cut lower bound
  `degBound ≤ cut.card + 2` when `|V| + 20 < 4 * degBound`.
- `KriesellMinimallyTough/EdgeCounting.lean` — zero-linear-error edge counting across critical
  cuts, small-order bound (`|V| ≤ 299`), and central cut-density exclusion `[43/125, 123/250]`.
- `KriesellMinimallyTough/CornerElimination.lean` — elimination of the low-`β` corner
  `(33/100, 43/125)` and high-`β` corner `(123/250, 1/2)`.
- `KriesellMinimallyTough/Main.lean` — assembly of the universal `33/100` minimum-degree bound.
- `KriesellMinimallyTough/RegularGraphs.lean` — closed families, atoms of regular 1-tough graphs,
  cubic and 4-regular impossibility, and regular-graph dichotomy.
- `KriesellMinimallyTough.lean` / `Solution.lean` — umbrella library and Palomar solution module.

## Building and verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

All proofs use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## References

- V. Chvátal, *Tough graphs and hamiltonian circuits*, Discrete Mathematics 5 (1973), 215–228,
  [DOI:10.1016/0012-365x(73)90138-6](https://doi.org/10.1016/0012-365x%2873%2990138-6).
- G. Y. Katona, D. Soltész, and K. Varga, *Properties of minimally $t$-tough graphs*, Discrete
  Mathematics 341 (2018), 221–231,
  [DOI:10.1016/j.disc.2017.08.033](https://doi.org/10.1016/j.disc.2017.08.033)
  ([arXiv:1604.02746](https://arxiv.org/abs/1604.02746)).
- G. Y. Katona and K. Varga, *Minimal toughness in special graph classes*,
  [arXiv:1802.00055](https://arxiv.org/abs/1802.00055) (2018).
- X. Hu, H. Ma, and W. Yang, *The minimum degree of minimally $t$-tough graphs*,
  [arXiv:2207.13025](https://arxiv.org/abs/2207.13025) (2022).
- H. Ma, X. Hu, and W. Yang, *On the minimum degree of minimally $t$-tough, claw-free graphs*,
  [arXiv:2311.08634](https://arxiv.org/abs/2311.08634) (2023).
- W. Zheng and L. Sun, *Disproof of a conjecture on minimally $t$-tough graphs*, Discrete
  Mathematics 347 (2024), 113982,
  [DOI:10.1016/j.disc.2024.113982](https://doi.org/10.1016/j.disc.2024.113982).
- K. Cheng, C. Li, and F. Liu, *Constructions of minimally $t$-tough regular graphs*,
  [arXiv:2412.12659](https://arxiv.org/abs/2412.12659) (2024).
- M. Hasanvand, *On the existence of minimally tough graphs having large minimum degrees*,
  [arXiv:2505.08131](https://arxiv.org/abs/2505.08131) (2025).
- S. Cao, J. Chen, and W. Zheng, *On minimally 1-tough $(K_1 \cup P_4)$-free graphs*,
  [arXiv:2607.07239](https://arxiv.org/abs/2607.07239) (2026).

## License

MIT License (see `LICENSE`).
