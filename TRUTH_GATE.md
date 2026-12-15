# TRUTH GATE: read this first

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718). This file is the root instruction for every
person and every automated agent that touches this repository. **Nothing from this repository is published,
released, deposited on Zenodo, cited or claimed unless the `Truth Gate` check is green on the exact commit
being cited.**

## The vacuity trap

A paper states its claim in mathematical English. Lean can check `formal_claim ↔ paper_claim` only once
`paper_claim` is itself written in Lean. If `paper_claim` were defined to be `formal_claim`, or unfolded to
it, or aliased it, `intended_correspondence` would be `Iff.rfl`: it would prove nothing, and the gate would
pass anything. That is forbidden.

## The lock

`HypercubeGassmann/Semantics.lean` holds, **for every labelled theorem, lemma or proposition of
`paper/hypercube-gassmann.tex`, and for Section 2.1, Table 1 and Table 2** (11 entries):

| id | paper | what it says |
| :--- | :--- | :--- |
| `prop_2_2` | Proposition 2.2 | P = σaσb = (0 1 3 2)(4 5)(6), order 4, a (2,2)-balanced Hamiltonian 4-cycle on V(Q₂) |
| `prop_dihedral` | Proposition 2.3 | σa² = σb² = 1, σaPσa = P⁻¹, the 8 listed words 1, P, P², P³, σa, σaP, σaP², σaP³ are pairwise distinct and are exactly ⟨σa,σb⟩ (dihedral of order 8) |
| `sec_2_1` | Section 2.1 | σa is x ↦ x⊕1 on V(Q₂), σb swaps 1 and 2, the reflected Gray code of Q₄ has spectrum (8,4,2,2) |
| `thm_torus` | Theorem 3.2 | the product-torus image is the explicit 16-cycle, Hamiltonian, totally balanced (4,4,4,4) |
| `lem_splice_sign` | Lemma 4.2 | conjugating a matching by a transposition multiplies the return map by it and flips its sign; after k splices the sign is (−1)^k times the base sign |
| `thm_ham_iff` | Theorem 4.3 | Hamiltonian iff the return map is a single cycle; sign −(−1)^|E|; −1 on Qₙ, n ≥ 2 |
| `thm_parity` | Theorem 4.4 | any Hamiltonian outcome on Qₙ, n ≥ 3, has an odd number of splices; none with four on Q₄ |
| `thm_five` | Theorems 4.5, 4.6 | at least 5 splices are needed on Q₄ and 5 suffice; for the paper's τ₁ = (0 5), τ₂ = (9 12), τ₃ = (6 15) on M₁ and τ₄ = (0 10), τ₅ = (12 15) on M₂: the closed forms of M₁, M₂, the Hamiltonian (4,4,4,4) union, the 16-cycle from 0 and P|_E |
| `tab_splices` | Table 1 | spectra and signs after steps 0 to 5 |
| `thm_general` | Theorem 5.1 (parts 1 and 2) | every Hamiltonian outcome on Q_(2^m) has odd length; k_spec(2^m) is even and every totally balanced Hamiltonian splice sequence has length ≥ k_spec(2^m)+1 |
| `tab_general` | Section 5 and Table 2 | n ∣ 2ⁿ iff n = 2^m; |Eₙ|, 2ⁿ/n and k_spec values and lower bounds k_spec+1 = 5, 97, 28673 for Q₄, Q₈, Q₁₆ |

Each entry consists of

* `paper_claim_<id>`: an independent transcription of what the paper says. Its doc comment carries the
  quote(s) verbatim from the paper's TeX source, the paper path and its sha256. It uses core and Mathlib
  vocabulary plus the paper's own objects (bipartite matchings, the splice, the return map, the alternating
  walk, bit-spectrum counts); it never mentions `formal_claim`, a proof-side constant (`bcds_H1`, `q4Cycle`,
  `final4`, `kSpec`, …) or the correspondence;
* `formal_claim_<id>`: the statement of the Lean theorem(s) that prove it;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions (never
  `Iff.rfl`, `rfl` or `id`);
* the public theorem `paper_claim_<id>_holds`, obtained only as `(intended_correspondence_<id>).mp` of
  `formal_claim_<id>_holds`.

`truth-gate.lock.json` records the paper sha256, the sha256 of every statement and proof block, the quotes
and the approval. Changing a locked statement or the paper needs a new lock (`python3 scripts/make-lock.py`)
in the same pull request. Never edit `Semantics.lean` or the lock to make the gate pass: a mismatch stays red
and is reported.

## What `scripts/verify-lock.sh` rejects

* a missing lock or semantics file; a `paper_claim` that mentions the development's proof-side constants or
  `formal_claim`, or whose text equals the formal statement's text;
* a correspondence proved by `rfl`/`Iff.rfl`/`Iff.refl`/`id`, or not proved in both directions; a public
  theorem not obtained via `.mp` of `formal_claim_<id>_holds`; a Lean theorem that is not in the source;
* a quote that is not verbatim in the paper and in `Semantics.lean`; a paper or hash mismatch;
* a labelled theorem, lemma or proposition of the paper with no lock entry;
* `sorry`, `admit`, `native_decide` or a custom `axiom` in any tracked `.lean` file; a failed `lake build`;
* any locked theorem or correspondence whose `#print axioms` is not a subset of `propext`,
  `Classical.choice`, `Quot.sound`, or that has `sorryAx`;
* with `--require-approval` (the CI setting): a lock that does not record an approval.

## Approval status

The approval record is in `truth-gate.lock.json` (field `approval`): all 11 entries are recorded as approved
under the standing rule of 2026-12-15, once the paper was verified to match the proven Lean statements. The
gate runs with `--require-approval` and fails if the record is missing. The kernel certifies only that the Lean
development proves the locked, independently transcribed statements.

## Rule for new theorems

A theorem added to the package and stated in the paper (with a `\label`) gets its lock entry in the same pull
request (the gate fails otherwise).
