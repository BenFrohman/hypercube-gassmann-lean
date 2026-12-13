# hypercube-gassmann-lean

[![Lean CI](https://github.com/BenFrohman/hypercube-gassmann-lean/actions/workflows/lean-ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/hypercube-gassmann-lean/actions/workflows/lean-ci.yml)
[![Paper PDF](https://github.com/BenFrohman/hypercube-gassmann-lean/actions/workflows/paper-pdf.yml/badge.svg?branch=main)](https://github.com/BenFrohman/hypercube-gassmann-lean/actions/workflows/paper-pdf.yml)
[![Code: Apache-2.0](https://img.shields.io/badge/code-Apache--2.0-blue.svg)](LICENSE)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39.svg)](https://orcid.org/0009-0006-7068-3718)
[![Lean](https://img.shields.io/badge/Lean-v4.22.0-informational.svg)](lean-toolchain)

Lean 4 formalization and manuscript for **Dihedral Involution Generation and Multi-Spliced Balanced Traversals on Hypercubes**
by Benjamin Stanley Frohman (Independent Researcher, Texas, United States; ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)).

- Lean toolchain: `leanprover/lean4:v4.22.0` (pinned in [`lean-toolchain`](lean-toolchain))
- Mathlib: `v4.22.0` (rev `79e94a093aff4a60fb1b1f92d9681e407124c2ca`, pinned in `lake-manifest.json`)
- Zero `sorry` / `admit` / `native_decide` / custom `axiom`; every theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (checked by [`VerifyAxioms.lean`](VerifyAxioms.lean) in CI).
- Paper source: [`paper/hypercube-gassmann.tex`](paper/hypercube-gassmann.tex) (PDF built by the `paper-pdf` workflow artifact).

## Results

### Stage 1: involution generation of C₄ (`HypercubeGassmann.lean`)
With σa = (0 1)(2 3) and σb = (1 2)(4 5) in `Equiv.Perm (Fin 7)` and P = σa σb:

| Theorem | Statement |
|---|---|
| `bcds_H1_orbit_steps` | P 0 = 1, P 1 = 3, P 3 = 2, P 2 = 0 |
| `bcds_H1_complement_steps` | P 4 = 5, P 5 = 4, P 6 = 6, so P = (0 1 3 2)(4 5)(6) |
| `bcds_H1_corner_order` | (P ^ 4) 0 = 0 |
| `bcds_H1_product_pow_four_eq_one` | P ^ 4 = 1 |
| `bcds_H1_Q2_balanced` | the orbit transitions are [1, 2, 1, 2], all Q₂ edges ((2,2)-balanced) |
| `orbit4_eq_g4` | [P⁰ 0, P¹ 0, P² 0, P³ 0] = [0, 1, 3, 2] |

### Stage 2a: product-torus lift Φ(r, c) = 4 g(r) + g(c) (`HypercubeGassmann.lean`)

| Theorem | Statement |
|---|---|
| `torusPath_nodup` | the 16 torus coordinates are distinct and cover ℤ₄ × ℤ₄ |
| `q4Cycle_eq` | Φ(𝒯) = [0, 1, 5, 13, 15, 7, 3, 2, 10, 11, 9, 8, 12, 14, 6, 4] |
| `q4Cycle_length`, `q4Cycle_nodup`, `q4Cycle_covers_Q4` | Hamiltonian on V(Q₄) |
| `q4Transitions_eq`, `q4Cycle_all_valid_edges` | every cyclic step is a single-bit edge |
| `q4Cycle_totally_balanced` | each bit flips exactly 4 times: (4,4,4,4) |

### Stage 2b: minimal 5-splice construction and parity obstruction (`HypercubeGassmann/Stage2BalancedQ4.lean`)

| Theorem | Statement |
|---|---|
| `sign_applySplices` | k non-degenerate face-splices multiply sign P₀ by (-1)^k |
| `sign_P_base_even` | the base return map (0 3)(5 6)(9 10)(12 15) on E is even |
| `no_four_splice_hamiltonian` | 4 face-splices of P_base_even never give an odd permutation (such as an 8-cycle on E) |
| `no_even_splice_hamiltonian` | the same for any even number of splices |
| `M1_M2_valid_matchings` | the spliced M₁, M₂ are fixed-point-free involutions along Q₄ edges |
| `balancedCycleQ4_explicit` | alternating walk = [0, 4, 6, 14, 15, 7, 5, 1, 3, 2, 10, 11, 9, 13, 12, 8] |
| `balancedCycleQ4_closes` | the 17th step returns to 0 |
| `balancedCycleQ4_is_hamiltonian` | 16 distinct vertices covering Q₄, every cyclic step a Q₄ edge |
| `balancedCycleQ4_totally_balanced` | (4,4,4,4) bit-flip balance |
| `induced_even_walk_eq` | the 5-splice permutation of `Fin 8` has sign -1 and equals M₂ ∘ M₁ on E |
| `induced_even_cycle` | that return map is the 8-cycle (0 6 15 5 3 10 9 12) |

Existence of balanced Gray codes is classical (Robinson–Cohn 1981; Wagner–West 1991; Bhat–Savage 1996).
The contribution here is the involution-conjugation face-splice parity obstruction (minimality of 5 splices) and the zero-`sorry` Lean 4 formalization. The edge-counting step (at least 4 splices are needed) is proved on paper in the manuscript.

## Build

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

Paper: `cd paper && pdflatex hypercube-gassmann.tex && pdflatex hypercube-gassmann.tex`

## License

Code: Apache License 2.0 ([LICENSE](LICENSE)). Manuscript: CC BY 4.0. See [NOTICE](NOTICE).
Copyright 2026 Benjamin Stanley Frohman.
