/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HypercubeGassmann
import HypercubeGassmann.MinimalityBridge

/-!
# Semantics: per-theorem Truth Gate lock entries

Each entry pairs a statement of the paper `paper/hypercube-gassmann.tex` (sha256
`cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9`) with

* `paper_claim_*`: an independent Lean transcription of the quoted English statement,
  written from the paper text (literal lists, explicit permutations), never defined as
  the corresponding formal claim;
* `formal_claim_*`: the conjunction of the statements of the Lean theorems that prove it;
* `intended_correspondence_*` : formal ↔ paper, whose forward direction derives the paper
  claim from the formal theorems (the reverse direction uses the proved formal claim);
* `paper_claim_*_holds`: the paper claim, obtained as `intended_correspondence_*.mp`.

Approval of every entry is recorded in `truth-gate.lock.json` (field `approval`), under the standing rule of
2026-12-15; `scripts/verify-lock.sh --require-approval` fails if it is not recorded.
-/

namespace HypercubeGassmann.Semantics

open Equiv HypercubeGassmann.Bridge HypercubeGassmann.Stage3

/-- Cyclic XOR transition sequence of a list of vertices (independent helper). -/
def cycDiffs (l : List Nat) : List Nat := List.zipWith (· ^^^ ·) l (l.rotate 1)

/-- σa = (0 1)(2 3), transcribed from Definition 2.1. -/
def sa : Perm (Fin 7) := swap 0 1 * swap 2 3
/-- σb = (1 2)(4 5), transcribed from Definition 2.1. -/
def sb : Perm (Fin 7) := swap 1 2 * swap 4 5

/-! ## Lock 1 — Proposition 2.2 (`prop:gassmann-c4`)

Quote: "The composite operator P = σa σb ∈ S_7 decomposes into disjoint cycles as
P = (0 1 3 2)(4 5)(6), satisfying ord(P) = lcm(4, 2, 1) = 4. Restricted to the invariant
2-cube vertex subset V(Q_2) = {0, 1, 2, 3}, P acts transitively as a (2,2)-balanced
Hamiltonian 4-cycle." (paper/hypercube-gassmann.tex, §2, sha256 cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9) -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Proposition 2.2 (prop:gassmann-c4)
@quote: "P = (0\;1\;3\;2)(4\;5)(6),"
@quote: "satisfying $\mathrm{ord}(P) = \mathrm{lcm}(4, 2, 1) = 4$"
@quote: "$P$ acts transitively as a $(2,2)$-balanced Hamiltonian $4$-cycle"
-/
def paper_claim_prop_2_2 : Prop :=
  (sa * sb) 0 = 1 ∧ (sa * sb) 1 = 3 ∧ (sa * sb) 3 = 2 ∧ (sa * sb) 2 = 0 ∧
  (sa * sb) 4 = 5 ∧ (sa * sb) 5 = 4 ∧ (sa * sb) 6 = 6 ∧
  orderOf (sa * sb) = 4 ∧ cycDiffs [0, 1, 3, 2] = [1, 2, 1, 2]

def formal_claim_prop_2_2 : Prop :=
  (let P := bcds_H1.σa * bcds_H1.σb; P 0 = 1 ∧ P 1 = 3 ∧ P 3 = 2 ∧ P 2 = 0) ∧
  (let P := bcds_H1.σa * bcds_H1.σb; P 4 = 5 ∧ P 5 = 4 ∧ P 6 = 6) ∧
  orderOf (bcds_H1.σa * bcds_H1.σb) = 4 ∧
  ((let P := fun (x : Fin 7) => (bcds_H1.σa * bcds_H1.σb) x
    [xor2 (0 : Fin 7).val (P 0).val, xor2 (1 : Fin 7).val (P 1).val,
      xor2 (3 : Fin 7).val (P 3).val, xor2 (2 : Fin 7).val (P 2).val] = [1, 2, 1, 2] ∧
    [1, 2, 1, 2].all isQ2Edge = true))

theorem formal_claim_prop_2_2_holds : formal_claim_prop_2_2 :=
  ⟨bcds_H1_orbit_steps, bcds_H1_complement_steps, bcds_H1_orderOf_eq_four, bcds_H1_Q2_balanced⟩

theorem intended_correspondence_prop_2_2 : formal_claim_prop_2_2 ↔ paper_claim_prop_2_2 := by
  constructor
  · rintro ⟨⟨h0, h1, h3, h2⟩, ⟨h4, h5, h6⟩, hord, -⟩
    exact ⟨h0, h1, h3, h2, h4, h5, h6, hord, by decide⟩
  · exact fun _ => formal_claim_prop_2_2_holds

theorem paper_claim_prop_2_2_holds : paper_claim_prop_2_2 :=
  intended_correspondence_prop_2_2.mp formal_claim_prop_2_2_holds

/-! ## Lock 2 — Proposition 2.3 (`prop:dihedral`)

Quote: "σa² = σb² = 1, σa P σa = P⁻¹, and ⟨σa, σb⟩ = {1, P, P², P³, σa, σa P, σa P², σa P³}
has exactly 8 elements; hence ⟨σa, σb⟩ is dihedral of order 8." -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Proposition 2.3 (prop:dihedral)
@quote: "$\sigma_a^2=\sigma_b^2=1$, $\sigma_a P\sigma_a=P^{-1}$, and $\langle\sigma_a,\sigma_b\rangle=\{1,P,P^2,P^3,\sigma_a,\sigma_aP,\sigma_aP^2,\sigma_aP^3\}$ has exactly $8$ elements; hence $\langle\sigma_a,\sigma_b\rangle$ is dihedral of order $8$."
-/
def paper_claim_prop_dihedral : Prop :=
  sa * sa = 1 ∧ sb * sb = 1 ∧ sa * (sa * sb) * sa = (sa * sb)⁻¹ ∧
  Nat.card (Subgroup.closure ({sa, sb} : Set (Perm (Fin 7)))) = 8 ∧
  (∀ g ∈ [1, sa * sb, (sa * sb) * (sa * sb), (sa * sb) * (sa * sb) * (sa * sb),
      sa, sa * (sa * sb), sa * ((sa * sb) * (sa * sb)),
      sa * ((sa * sb) * (sa * sb) * (sa * sb))],
    g ∈ Subgroup.closure ({sa, sb} : Set (Perm (Fin 7)))) ∧
  -- the eight listed words are pairwise distinct, and the generated subgroup is exactly this set
  List.Nodup [1, sa * sb, (sa * sb) * (sa * sb), (sa * sb) * (sa * sb) * (sa * sb),
      sa, sa * (sa * sb), sa * ((sa * sb) * (sa * sb)),
      sa * ((sa * sb) * (sa * sb) * (sa * sb))] ∧
  ((Subgroup.closure ({sa, sb} : Set (Perm (Fin 7))) : Set (Perm (Fin 7))) =
    {g | g ∈ [1, sa * sb, (sa * sb) * (sa * sb), (sa * sb) * (sa * sb) * (sa * sb),
      sa, sa * (sa * sb), sa * ((sa * sb) * (sa * sb)),
      sa * ((sa * sb) * (sa * sb) * (sa * sb))]})

def formal_claim_prop_dihedral : Prop :=
  (bcds_H1.σa ^ 2 = 1 ∧ bcds_H1.σb ^ 2 = 1 ∧
    orderOf (bcds_H1.σa * bcds_H1.σb) = 4 ∧
    bcds_H1.σa * (bcds_H1.σa * bcds_H1.σb) * bcds_H1.σa = (bcds_H1.σa * bcds_H1.σb)⁻¹ ∧
    Nat.card (Subgroup.closure ({bcds_H1.σa, bcds_H1.σb} : Set (Perm (Fin 7)))) = 8) ∧
  Subgroup.closure {bcds_H1.σa, bcds_H1.σb} = dihedralSubgroup ∧
  dihedralElems.Nodup ∧ (∀ g, g ∈ dihedralSubgroup ↔ g ∈ dihedralElems)

theorem formal_claim_prop_dihedral_holds : formal_claim_prop_dihedral :=
  ⟨bcds_H1_dihedral_order_eight, closure_eq_dihedralSubgroup, dihedralElems_nodup,
    fun _ => Iff.rfl⟩

theorem intended_correspondence_prop_dihedral :
    formal_claim_prop_dihedral ↔ paper_claim_prop_dihedral := by
  constructor
  · rintro ⟨⟨ha, hb, -, hrel, hcard⟩, hcl, hnd, hmem⟩
    have hcl' : Subgroup.closure ({sa, sb} : Set (Perm (Fin 7))) = dihedralSubgroup := hcl
    refine ⟨by rw [← pow_two]; exact ha, by rw [← pow_two]; exact hb, hrel, hcard, ?_, hnd, ?_⟩
    · intro g hg
      rw [hcl']
      exact hg
    · ext g
      show g ∈ Subgroup.closure ({sa, sb} : Set (Perm (Fin 7))) ↔ g ∈ dihedralElems
      rw [hcl']
      exact hmem g
  · exact fun _ => formal_claim_prop_dihedral_holds

theorem paper_claim_prop_dihedral_holds : paper_claim_prop_dihedral :=
  intended_correspondence_prop_dihedral.mp formal_claim_prop_dihedral_holds

/-! ## Lock 3 — §2.1 (reflected Gray code and the action of σa, σb on Q₂)

Quote: "σa = (0 1)(2 3) is the full Bit-0 hypercube matching x ↦ x ⊕ 1 on V(Q_2)";
"σb|_{Q_2} = (1 2) swaps the antipodal corners 1 = 01₂ and 2 = 10₂";
"the standard binary-reflected Gray code k ↦ k ⊕ ⌊k/2⌋ is Hamiltonian but has the
skewed transition spectrum (8, 4, 2, 2)." -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Section 2.1 (sigma actions on Q_2, reflected Gray spectrum)
@quote: "$\sigma_a = (0\;1)(2\;3)$ is the \textbf{full Bit-0 hypercube matching} $x \mapsto x \oplus 1$ on $V(Q_2)$."
@quote: "$\sigma_b|_{Q_2} = (1\;2)$ swaps the antipodal corners $1=01_2$ and $2=10_2$"
@quote: "the standard binary-reflected Gray code $k\mapsto k\oplus\lfloor k/2\rfloor$ is Hamiltonian but has the skewed transition spectrum $(8, 4, 2, 2)$"
-/
def paper_claim_sec_2_1 : Prop :=
  (∀ x : Fin 7, x.val < 4 → (sa x).val = x.val ^^^ 1) ∧
  (sb 0 = 0 ∧ sb 1 = 2 ∧ sb 2 = 1 ∧ sb 3 = 3) ∧
  (let G := [0, 1, 3, 2, 6, 7, 5, 4, 12, 13, 15, 14, 10, 11, 9, 8]
   (∀ k < 16, G.getD k 0 = k ^^^ (k / 2)) ∧ G.length = 16 ∧ G.Nodup ∧
   (cycDiffs G).count 1 = 8 ∧ (cycDiffs G).count 2 = 4 ∧
   (cycDiffs G).count 4 = 2 ∧ (cycDiffs G).count 8 = 2 ∧
   (cycDiffs G).all (fun d => d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8))

def formal_claim_sec_2_1 : Prop :=
  (((bcds_H1.σa 0).val = 0 ^^^ 1 ∧ (bcds_H1.σa 1).val = 1 ^^^ 1 ∧
      (bcds_H1.σa 2).val = 2 ^^^ 1 ∧ (bcds_H1.σa 3).val = 3 ^^^ 1) ∧
    (bcds_H1.σb 0 = 0 ∧ bcds_H1.σb 1 = 2 ∧ bcds_H1.σb 2 = 1 ∧ bcds_H1.σb 3 = 3)) ∧
  (reflectedGray4.length = 16 ∧ reflectedGray4.Nodup ∧
    reflectedGray4Transitions.all isQ4Edge = true ∧
    reflectedGray4Transitions.count 1 = 8 ∧ reflectedGray4Transitions.count 2 = 4 ∧
    reflectedGray4Transitions.count 4 = 2 ∧ reflectedGray4Transitions.count 8 = 2)

theorem formal_claim_sec_2_1_holds : formal_claim_sec_2_1 :=
  ⟨bcds_H1_sigma_actions, reflectedGray4_spectrum⟩

theorem intended_correspondence_sec_2_1 : formal_claim_sec_2_1 ↔ paper_claim_sec_2_1 := by
  constructor
  · rintro ⟨⟨⟨a0, a1, a2, a3⟩, hb⟩, -⟩
    refine ⟨?_, hb, by decide⟩
    intro x hx
    match x, hx with
    | ⟨0, _⟩, _ => exact a0
    | ⟨1, _⟩, _ => exact a1
    | ⟨2, _⟩, _ => exact a2
    | ⟨3, _⟩, _ => exact a3
  · exact fun _ => formal_claim_sec_2_1_holds

theorem paper_claim_sec_2_1_holds : paper_claim_sec_2_1 :=
  intended_correspondence_sec_2_1.mp formal_claim_sec_2_1_holds

/-! ## Lock 4 — Theorem 3.2 (`thm:torus`)

Quote: "Its image Φ(𝒯) is the 16-vertex cycle (0, 1, 5, 13, 15, 7, 3, 2, 10, 11, 9, 8, 12, 14,
6, 4) in Q_4, which is Hamiltonian and totally balanced with transition spectrum (4,4,4,4)."
with Φ(r, c) = 4 g(r) + g(c), g = (0, 1, 3, 2), and 𝒯 the listed 16 torus coordinates. -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Theorem 3.2 (thm:torus)
@quote: "\Phi(r, c) = 4\,g(r) + g(c)."
@quote: "\bigl(g(0), g(1), g(2), g(3)\bigr) = (0, 1, 3, 2)."
@quote: "&(0,0),\,(0,1),\,(1,1),\,(2,1),\,(2,2),\,(1,2),\,(0,2),\,(0,3), \\"
@quote: "&(3,3),\,(3,2),\,(3,1),\,(3,0),\,(2,0),\,(2,3),\,(1,3),\,(1,0)"
@quote: "(0, 1, 5, 13, 15, 7, 3, 2, 10, 11, 9, 8, 12, 14, 6, 4)"
@quote: "in $Q_4$, which is Hamiltonian and totally balanced with transition spectrum $(4,4,4,4)$."
-/
def paper_claim_thm_torus : Prop :=
  let g : List Nat := [0, 1, 3, 2]
  let T : List (Nat × Nat) := [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (1, 2), (0, 2), (0, 3),
    (3, 3), (3, 2), (3, 1), (3, 0), (2, 0), (2, 3), (1, 3), (1, 0)]
  let C : List Nat := [0, 1, 5, 13, 15, 7, 3, 2, 10, 11, 9, 8, 12, 14, 6, 4]
  T.map (fun rc => 4 * g.getD rc.1 0 + g.getD rc.2 0) = C ∧
  C.length = 16 ∧ C.Nodup ∧ (∀ v < 16, v ∈ C) ∧
  (cycDiffs C).all (fun d => d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧
  (cycDiffs C).count 1 = 4 ∧ (cycDiffs C).count 2 = 4 ∧
  (cycDiffs C).count 4 = 4 ∧ (cycDiffs C).count 8 = 4

def formal_claim_thm_torus : Prop :=
  q4Cycle = [0, 1, 5, 13, 15, 7, 3, 2, 10, 11, 9, 8, 12, 14, 6, 4] ∧ orbit4 = g4 ∧
  q4Cycle.length = 16 ∧ q4Cycle.Nodup ∧
  q4Transitions = [1, 4, 8, 2, 8, 4, 1, 8, 1, 2, 1, 4, 2, 8, 2, 4] ∧
  q4Transitions.all isQ4Edge = true ∧
  (q4Transitions.count 1 = 4 ∧ q4Transitions.count 2 = 4 ∧
    q4Transitions.count 4 = 4 ∧ q4Transitions.count 8 = 4)

theorem formal_claim_thm_torus_holds : formal_claim_thm_torus :=
  ⟨q4Cycle_eq, orbit4_eq_g4, q4Cycle_length, q4Cycle_nodup, q4Transitions_eq,
    q4Cycle_all_valid_edges, q4Cycle_totally_balanced⟩

theorem intended_correspondence_thm_torus : formal_claim_thm_torus ↔ paper_claim_thm_torus := by
  constructor
  · rintro ⟨hC, -, hlen, hnd, -, -, -⟩
    rw [hC] at hlen hnd
    refine ⟨by decide, hlen, hnd, ?_⟩
    decide
  · exact fun _ => formal_claim_thm_torus_holds

theorem paper_claim_thm_torus_holds : paper_claim_thm_torus :=
  intended_correspondence_thm_torus.mp formal_claim_thm_torus_holds

/-! ## Lock 5 — Lemma 4.2 (`lem:splice-sign`)

Quote: "Let τ = (u v) with u ≠ v ∈ E. Then τ M_i τ is again a bipartite perfect matching, and
(i) splicing M_1 by τ replaces P|_E by P|_E ∘ τ (right multiplication); (ii) splicing M_2 by τ
replaces P|_E by τ ∘ P|_E (left multiplication). In both cases sgn(P'|_E) = −sgn(P|_E)." -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Lemma 4.2 (lem:splice-sign)
@quote: "Let $\tau=(u\;v)$ with $u\neq v\in E$. Then $\tau M_i\tau$ is again a bipartite perfect matching, and"
@quote: "\item splicing $M_1$ by $\tau$ replaces $P|_E$ by $P|_E\circ\tau$ (right multiplication);"
@quote: "\item splicing $M_2$ by $\tau$ replaces $P|_E$ by $\tau\circ P|_E$ (left multiplication)."
@quote: "In both cases $\operatorname{sgn}(P'|_E)=-\operatorname{sgn}(P|_E)$."
@quote: "Consequently, after any sequence of $k$ splices, $\operatorname{sgn}(P^{(k)}|_E)=(-1)^k\operatorname{sgn}(P^{(0)}|_E)$."
-/
def paper_claim_lem_splice_sign : Prop :=
  (∀ (α : Type) [Fintype α] [DecidableEq α] (E : α → Prop) [DecidablePred E]
    (p : MPair E) (u v : {x // E x}), u ≠ v →
    IsBipMatching E (swap (u : α) (v : α) * p.M1 * swap (u : α) (v : α)) ∧
    IsBipMatching E (swap (u : α) (v : α) * p.M2 * swap (u : α) (v : α)) ∧
    (∀ x : {x // E x}, (returnMap (splice p (.right, u, v)) x : α) =
      p.M2 (p.M1 (swap u v x))) ∧
    (∀ x : {x // E x}, (returnMap (splice p (.left, u, v)) x : α) =
      swap (u : α) (v : α) (p.M2 (p.M1 x))) ∧
    Perm.sign (returnMap (splice p (.right, u, v))) = -Perm.sign (returnMap p) ∧
    Perm.sign (returnMap (splice p (.left, u, v))) = -Perm.sign (returnMap p)) ∧
  -- after any sequence of k splices, sgn(P^(k)|_E) = (-1)^k sgn(P^(0)|_E)
  (∀ (α : Type) [Fintype α] [DecidableEq α] (E : α → Prop) [DecidablePred E]
    (p : MPair E) (k : ℕ) (L : List (SpliceSide × {x // E x} × {x // E x})),
    L.length = k → (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    Perm.sign (returnMap (L.foldl splice p)) = (-1) ^ k * Perm.sign (returnMap p))

def formal_claim_lem_splice_sign : Prop :=
  (∀ (α : Type) [Fintype α] [DecidableEq α] (E : α → Prop) [DecidablePred E]
    (p : MPair E) (u v : {x // E x}),
    returnMap (splice p (.right, u, v)) = returnMap p * swap u v ∧
    returnMap (splice p (.left, u, v)) = swap u v * returnMap p) ∧
  (∀ (α : Type) [Fintype α] [DecidableEq α] (E : α → Prop) [DecidablePred E]
    (p : MPair E) (L : List (SpliceSide × {x // E x} × {x // E x})),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    Perm.sign (returnMap (L.foldl splice p)) = (-1 : ℤˣ) ^ L.length * Perm.sign (returnMap p))

theorem formal_claim_lem_splice_sign_holds : formal_claim_lem_splice_sign :=
  ⟨fun _ _ _ _ _ p u v => ⟨returnMap_splice_right p u v, returnMap_splice_left p u v⟩,
    fun _ _ _ _ _ p L hne => sign_returnMap_foldl p L hne⟩

theorem intended_correspondence_lem_splice_sign :
    formal_claim_lem_splice_sign ↔ paper_claim_lem_splice_sign := by
  constructor
  · rintro ⟨h, hk⟩
    refine ⟨?_, ?_⟩
    · intro α _ _ E _ p u v huv
      obtain ⟨hr, hl⟩ := h α E p u v
      refine ⟨p.h1.conj u v, p.h2.conj u v, fun x => ?_, fun x => ?_, ?_, ?_⟩
      · rw [hr]; rfl
      · rw [hl, Perm.mul_apply, coe_swap_subtype]; rfl
      · rw [hr, Perm.sign_mul, Perm.sign_swap huv, mul_neg_one]
      · rw [hl, Perm.sign_mul, Perm.sign_swap huv, neg_one_mul]
    · intro α _ _ E _ p k L hlen hne
      subst hlen
      exact hk α E p L hne
  · exact fun _ => formal_claim_lem_splice_sign_holds

theorem paper_claim_lem_splice_sign_holds : paper_claim_lem_splice_sign :=
  intended_correspondence_lem_splice_sign.mp formal_claim_lem_splice_sign_holds

/-! ## Lock 6 — Theorem 4.3 (`thm:ham-iff`)

Quote: "Let M_1, M_2 be bipartite perfect matchings with |E| ≥ 2. Then M_1 ∪ M_2 is a single
Hamiltonian cycle if and only if P|_E is a single cycle whose support is all of E. In that case
sgn(P|_E) = −(−1)^{|E|}; on Q_n, n ≥ 2, this is −1." -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Theorem 4.3 (thm:ham-iff)
@quote: "Let $M_1,M_2$ be bipartite perfect matchings with $|E|\ge 2$. Then $M_1\cup M_2$ is a single Hamiltonian cycle if and only if $P|_E$ is a single cycle whose support is all of $E$. In that case $\operatorname{sgn}(P|_E)=-(-1)^{|E|}$; on $Q_n$, $n\ge 2$, this is $-1$."
-/
def paper_claim_thm_ham_iff : Prop :=
  (∀ (α : Type) [Fintype α] [DecidableEq α] (E : α → Prop) [DecidablePred E] (p : MPair E),
    2 ≤ Fintype.card {x // E x} →
    ((∃ x0, E x0 ∧ ∀ y : α, ∃ k, altWalkF p.M1 p.M2 x0 k = y) ↔
      (returnMap p).IsCycle ∧ ∀ x, returnMap p x ≠ x) ∧
    ((∃ x0, E x0 ∧ ∀ y : α, ∃ k, altWalkF p.M1 p.M2 x0 k = y) →
      Perm.sign (returnMap p) = -(-1) ^ Fintype.card {x // E x})) ∧
  (∀ n ≥ 2, Fintype.card {x // evenW n x} = 2 ^ (n - 1) ∧
    ∀ p : MPair (evenW n), IsHamiltonianPair p → Perm.sign (returnMap p) = -1)

def formal_claim_thm_ham_iff : Prop :=
  (∀ (α : Type) [Fintype α] [DecidableEq α] (E : α → Prop) [DecidablePred E] (p : MPair E),
    2 ≤ Fintype.card {x // E x} →
    (IsHamiltonianPair p ↔ (returnMap p).IsCycle ∧ (returnMap p).support = Finset.univ) ∧
    (IsHamiltonianPair p → Perm.sign (returnMap p) = -(-1) ^ Fintype.card {x // E x})) ∧
  (∀ n ≥ 1, Fintype.card {x // evenW n x} = 2 ^ (n - 1)) ∧
  (∀ n ≥ 2, ∀ p : MPair (evenW n), IsHamiltonianPair p → Perm.sign (returnMap p) = -1)

theorem formal_claim_thm_ham_iff_holds : formal_claim_thm_ham_iff :=
  ⟨fun _ _ _ _ _ p hc => ⟨hamiltonian_iff_returnMap_cycle p hc, hamiltonian_sign p hc⟩,
    fun n hn => card_evenVertices n hn,
    fun n hn p hH => sign_returnMap_hamiltonian_Qn n hn p hH⟩

theorem intended_correspondence_thm_ham_iff :
    formal_claim_thm_ham_iff ↔ paper_claim_thm_ham_iff := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun α _ _ E _ p hc => ?_, fun n hn => ⟨h2 n (by omega), h3 n hn⟩⟩
    obtain ⟨hiff, hsign⟩ := h1 α E p hc
    have hsupp : (returnMap p).support = Finset.univ ↔ ∀ x, returnMap p x ≠ x := by
      rw [Finset.eq_univ_iff_forall]
      exact forall_congr' fun x => Perm.mem_support
    exact ⟨hiff.trans (and_congr_right fun _ => hsupp), hsign⟩
  · exact fun _ => formal_claim_thm_ham_iff_holds

theorem paper_claim_thm_ham_iff_holds : paper_claim_thm_ham_iff :=
  intended_correspondence_thm_ham_iff.mp formal_claim_thm_ham_iff_holds

/-! ## Lock 7 — Theorem 4.4 (`thm:parity`)

Quote: "For n ≥ 3, any sequence of elementary splices transforming (M_1^(0), M_2^(0)) into a
Hamiltonian cycle of Q_n has odd length. In particular, on Q_4 no sequence of four splices
produces a Hamiltonian cycle." -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Theorem 4.4 (thm:parity)
@quote: "For $n\ge 3$, any sequence of elementary splices transforming $(M_1^{(0)},M_2^{(0)})$ into a Hamiltonian cycle of $Q_n$ has odd length. In particular, on $Q_4$ no sequence of four splices produces a Hamiltonian cycle."
-/
def paper_claim_thm_parity : Prop :=
  (∀ n (hn : 3 ≤ n) (L : List (SpliceSide × {x // evenW n x} × {x // evenW n x})),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    IsHamiltonianPair (L.foldl splice (basePair n (by omega))) → L.length % 2 = 1) ∧
  (∀ L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) → L.length = 4 →
    ¬ IsHamiltonianPair (L.foldl splice (basePair (2 ^ 2) (by norm_num))))

def formal_claim_thm_parity : Prop :=
  ∀ n (hn : 3 ≤ n) (L : List (SpliceSide × {x // evenW n x} × {x // evenW n x})),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    IsHamiltonianPair (L.foldl splice (basePair n (by omega))) → Odd L.length

theorem formal_claim_thm_parity_holds : formal_claim_thm_parity :=
  fun n hn L hne hH => hamiltonian_splice_count_odd n hn L hne hH

theorem intended_correspondence_thm_parity : formal_claim_thm_parity ↔ paper_claim_thm_parity := by
  constructor
  · intro h
    refine ⟨fun n hn L hne hH => Nat.odd_iff.mp (h n hn L hne hH), fun L hne hlen hH => ?_⟩
    have hodd := h (2 ^ 2) (by norm_num) L hne hH
    rw [hlen] at hodd
    exact absurd hodd (by decide)
  · exact fun _ => formal_claim_thm_parity_holds

theorem paper_claim_thm_parity_holds : paper_claim_thm_parity :=
  intended_correspondence_thm_parity.mp formal_claim_thm_parity_holds

/-! ## Lock 8 — Theorems 4.5 and 4.6 (`thm:five-minimal`, `thm:five-explicit`)

Quote: "Any sequence of elementary splices (in particular face-splices) transforming four
parallel copies of C_4 into a (4,4,4,4) totally balanced Hamiltonian cycle of Q_4 uses at least
5 splices, and 5 splices suffice"; "Tracing (M_1, M_2) alternately from 0 yields the 16-cycle
0 → 4 → 6 → 14 → 15 → 7 → 5 → 1 → 3 → 2 → 10 → 11 → 9 → 13 → 12 → 8 → 0";
"P|_E = (0 6 15 5 3 10 9 12)". -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Theorems 4.5 and 4.6 (thm:five-minimal, thm:five-explicit)
@quote: "Any sequence of elementary splices (in particular face-splices) transforming four parallel copies of $C_4$ into a $(4,4,4,4)$ totally balanced Hamiltonian cycle of $Q_4$ uses at least $5$ splices, and $5$ splices suffice"
@quote: "0 \xrightarrow{4} 4 \xrightarrow{2} 6 \xrightarrow{8} 14 \xrightarrow{1} 15 \xrightarrow{8} 7 \xrightarrow{2} 5 \xrightarrow{4} 1 \xrightarrow{2} 3 \xrightarrow{1} 2 \xrightarrow{8} 10 \xrightarrow{1} 11 \xrightarrow{2} 9 \xrightarrow{4} 13 \xrightarrow{1} 12 \xrightarrow{4} 8 \xrightarrow{8} 0,"
@quote: "P|_E=(0\;6\;15\;5\;3\;10\;9\;12),"
@quote: "Define five even-vertex transpositions $\tau_1 = (0\;5)$, $\tau_2 = (9\;12)$, $\tau_3 = (6\;15)$, $\tau_4 = (0\;10)$, and $\tau_5 = (12\;15)$, and set:"
@quote: "M_1 = (\tau_3 \tau_2 \tau_1) \, M_1^{(0)} \, (\tau_1 \tau_2 \tau_3), \qquad"
@quote: "M_2 = (\tau_5 \tau_4) \, M_2^{(0)} \, (\tau_4 \tau_5)."
@quote: "Then $M_1$ and $M_2$ are perfect matchings of $Q_4$, the return map is the $8$-cycle"
@quote: "and $M_1 \cup M_2$ forms a single $(4,4,4,4)$ Totally Balanced Hamiltonian cycle on $Q_4$."
-/
def paper_claim_thm_five : Prop :=
  ((∀ L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    IsHamiltonianPair (L.foldl splice (basePair (2 ^ 2) (by norm_num))) →
    TotallyBalanced (2 ^ 2) (L.foldl splice (basePair (2 ^ 2) (by norm_num))) →
    5 ≤ L.length) ∧
  (∃ L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}),
    L.length = 5 ∧ (∀ s ∈ L, s.2.1 ≠ s.2.2) ∧
    IsHamiltonianPair (L.foldl splice (basePair (2 ^ 2) (by norm_num))) ∧
    TotallyBalanced (2 ^ 2) (L.foldl splice (basePair (2 ^ 2) (by norm_num))) ∧
    (List.range 17).map (fun k => (altWalk (L.foldl splice (basePair (2 ^ 2) (by norm_num)))
      0 k).val) = [0, 4, 6, 14, 15, 7, 5, 1, 3, 2, 10, 11, 9, 13, 12, 8, 0] ∧
    [0, 6, 15, 5, 3, 10, 9, 12].map (fun v : Fin 16 =>
      ((L.foldl splice (basePair (2 ^ 2) (by norm_num))).M2
        ((L.foldl splice (basePair (2 ^ 2) (by norm_num))).M1 v)).val) =
      [6, 15, 5, 3, 10, 9, 12, 0])) ∧
  -- Theorem 4.6 with the paper's five transpositions: τ₁ = (0 5), τ₂ = (9 12), τ₃ = (6 15) spliced
  -- into M₁ and τ₄ = (0 10), τ₅ = (12 15) spliced into M₂
  (let L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}) :=
      [(.right, ⟨(0 : Fin 16), by decide⟩, ⟨(5 : Fin 16), by decide⟩),
       (.right, ⟨(9 : Fin 16), by decide⟩, ⟨(12 : Fin 16), by decide⟩),
       (.right, ⟨(6 : Fin 16), by decide⟩, ⟨(15 : Fin 16), by decide⟩),
       (.left, ⟨(0 : Fin 16), by decide⟩, ⟨(10 : Fin 16), by decide⟩),
       (.left, ⟨(12 : Fin 16), by decide⟩, ⟨(15 : Fin 16), by decide⟩)]
   let B := L.foldl splice (basePair (2 ^ 2) (by norm_num))
   L.length = 5 ∧
   B.M1 = swap (6 : Fin 16) 15 * swap 9 12 * swap 0 5 * (basePair (2 ^ 2) (by norm_num)).M1 *
      (swap 0 5 * swap 9 12 * swap 6 15) ∧
   B.M2 = swap (12 : Fin 16) 15 * swap 0 10 * (basePair (2 ^ 2) (by norm_num)).M2 *
      (swap 0 10 * swap 12 15) ∧
   IsHamiltonianPair B ∧ TotallyBalanced (2 ^ 2) B ∧
   (List.range 17).map (fun k => (altWalk B 0 k).val) =
      [0, 4, 6, 14, 15, 7, 5, 1, 3, 2, 10, 11, 9, 13, 12, 8, 0] ∧
   [0, 6, 15, 5, 3, 10, 9, 12].map (fun v : Fin 16 => (B.M2 (B.M1 v)).val) =
      [6, 15, 5, 3, 10, 9, 12, 0])

def formal_claim_thm_five : Prop :=
  (((∀ L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}),
      (∀ s ∈ L, s.2.1 ≠ s.2.2) →
      IsHamiltonianPair (L.foldl splice (basePair (2 ^ 2) (by norm_num))) →
      TotallyBalanced (2 ^ 2) (L.foldl splice (basePair (2 ^ 2) (by norm_num))) →
      5 ≤ L.length) ∧
    (∃ L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}),
      (∀ s ∈ L, s.2.1 ≠ s.2.2) ∧ L.length = 5 ∧
      IsHamiltonianPair (L.foldl splice (basePair (2 ^ 2) (by norm_num))) ∧
      TotallyBalanced (2 ^ 2) (L.foldl splice (basePair (2 ^ 2) (by norm_num))))) ∧
  ((∀ x : Fin (2 ^ 2 ^ 2), final4.M1 x = HypercubeGassmann.Stage2.M1_final x) ∧
    (∀ x : Fin (2 ^ 2 ^ 2), final4.M2 x = HypercubeGassmann.Stage2.M2_final x)) ∧
  HypercubeGassmann.Stage2.balancedCycleQ4 =
    [0, 4, 6, 14, 15, 7, 5, 1, 3, 2, 10, 11, 9, 13, 12, 8]) ∧
  (fiveSplicesPair.length = 5 ∧
   final4.M1 = swap (6 : Fin 16) 15 * swap 9 12 * swap 0 5 * (basePair (2 ^ 2) (by norm_num)).M1 *
      (swap 0 5 * swap 9 12 * swap 6 15) ∧
   final4.M2 = swap (12 : Fin 16) 15 * swap 0 10 * (basePair (2 ^ 2) (by norm_num)).M2 *
      (swap 0 10 * swap 12 15) ∧
   IsHamiltonianPair final4 ∧ TotallyBalanced (2 ^ 2) final4 ∧
   (List.range 17).map (fun k => (altWalk final4 0 k).val) =
      [0, 4, 6, 14, 15, 7, 5, 1, 3, 2, 10, 11, 9, 13, 12, 8, 0] ∧
   [0, 6, 15, 5, 3, 10, 9, 12].map (fun v : Fin 16 => (final4.M2 (final4.M1 v)).val) =
      [6, 15, 5, 3, 10, 9, 12, 0])

theorem formal_claim_thm_five_holds : formal_claim_thm_five :=
  ⟨⟨five_is_exact_minimum_Q4, final4_eq_stage2, HypercubeGassmann.Stage2.balancedCycleQ4_explicit⟩,
    fiveSplicesPair_length, final4_M1_eq, final4_M2_eq, final4_hamiltonian,
    final4_totallyBalanced, final4_trace, final4_returnMap_cycle⟩

theorem intended_correspondence_thm_five : formal_claim_thm_five ↔ paper_claim_thm_five := by
  constructor
  · rintro ⟨⟨⟨hmin, -⟩, -, -⟩, hlen, hM1, hM2, hH, hB, htr, hPE⟩
    refine ⟨⟨hmin, fiveSplicesPair, rfl, by decide, final4_hamiltonian, final4_totallyBalanced,
      ?_, ?_⟩, ?_⟩
    · show (List.range 17).map (fun k => (altWalk final4 0 k).val) = _
      decide +kernel
    · show [0, 6, 15, 5, 3, 10, 9, 12].map (fun v : Fin 16 => (final4.M2 (final4.M1 v)).val) = _
      decide +kernel
    · exact ⟨hlen, hM1, hM2, hH, hB, htr, hPE⟩
  · exact fun _ => formal_claim_thm_five_holds

theorem paper_claim_thm_five_holds : paper_claim_thm_five :=
  intended_correspondence_thm_five.mp formal_claim_thm_five_holds

/-! ## Lock 9 — Table 1 (`tab:splices`)

Quote: the spectra (8,8,0,0), (6,8,2,0), (4,8,4,0), (2,8,4,2), (2,6,4,4), (4,4,4,4) and signs
+1, −1, +1, −1, +1, −1 after steps 0–5. -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Table 1 (tab:splices)
@quote: "$(8,8,0,0)$ & $+1$"
@quote: "$(6,8,2,0)$ & $-1$"
@quote: "$(4,8,4,0)$ & $+1$"
@quote: "$(2,8,4,2)$ & $-1$"
@quote: "$(2,6,4,4)$ & $+1$"
@quote: "$(4,4,4,4)$ & $-1$"
-/
def paper_claim_tab_splices : Prop :=
  (List.range 6).map (fun k => [dirCount (2 ^ 2) (pair4 k) 1, dirCount (2 ^ 2) (pair4 k) 2,
      dirCount (2 ^ 2) (pair4 k) 4, dirCount (2 ^ 2) (pair4 k) 8]) =
    [[8, 8, 0, 0], [6, 8, 2, 0], [4, 8, 4, 0], [2, 8, 4, 2], [2, 6, 4, 4], [4, 4, 4, 4]] ∧
  (List.range 6).map (fun k => Perm.sign (returnMap (pair4 k))) = [1, -1, 1, -1, 1, -1]

def formal_claim_tab_splices : Prop :=
  (List.range 6).map (fun k => [dirCount (2 ^ 2) (pair4 k) 1, dirCount (2 ^ 2) (pair4 k) 2,
      dirCount (2 ^ 2) (pair4 k) 4, dirCount (2 ^ 2) (pair4 k) 8]) =
    [[8, 8, 0, 0], [6, 8, 2, 0], [4, 8, 4, 0], [2, 8, 4, 2], [2, 6, 4, 4], [4, 4, 4, 4]] ∧
  ∀ k ≤ 5, Perm.sign (returnMap (pair4 k)) = (-1 : ℤˣ) ^ k

theorem formal_claim_tab_splices_holds : formal_claim_tab_splices :=
  ⟨fiveSplices_spectra, fiveSplices_signs⟩

theorem intended_correspondence_tab_splices :
    formal_claim_tab_splices ↔ paper_claim_tab_splices := by
  constructor
  · rintro ⟨hs, hsg⟩
    refine ⟨hs, ?_⟩
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append]
    rw [hsg 0 (by norm_num), hsg 1 (by norm_num), hsg 2 (by norm_num), hsg 3 (by norm_num),
      hsg 4 (by norm_num), hsg 5 (by norm_num)]
    decide
  · exact fun _ => formal_claim_tab_splices_holds

theorem paper_claim_tab_splices_holds : paper_claim_tab_splices :=
  intended_correspondence_tab_splices.mp formal_claim_tab_splices_holds

/-! ## Lock 10 — Theorem 5.1 (`thm:general-parity`)

Quote: "k_spec(2^m) = (2^m − 2) 2^{2^m − m − 1} is strictly even for every m ≥ 2. Consequently,
no sequence of k_spec(2^m) splices can produce a totally balanced Hamiltonian cycle on
Q_{2^m}, and every sequence that does has length at least k_spec(2^m) + 1." -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Theorem 5.1 (thm:general-parity), part 2
@quote: "k_{\mathrm{spec}}(2^m) = \frac{n - 2}{2}\cdot\frac{2^n}{n}"
@quote: "= (2^m - 2)\,2^{2^m - m - 1},"
@quote: "is strictly \textbf{even} for every $m \ge 2$. Consequently, no sequence of"
@quote: "$k_{\mathrm{spec}}(2^m)$ splices can produce a totally balanced Hamiltonian"
@quote: "cycle on $Q_{2^m}$, and every sequence that does has length at least $k_{\mathrm{spec}}(2^m) + 1$."
@quote: "Any sequence of elementary splices converting $(M_1^{(0)}, M_2^{(0)})$"
@quote: "into a Hamiltonian cycle on $Q_n$ has strictly \textbf{odd} length $k$."
-/
def paper_claim_thm_general : Prop :=
  (∀ m (hm : 2 ≤ m),
    (2 ^ m - 2) * 2 ^ (2 ^ m - m - 1) % 2 = 0 ∧
    ∀ (L : List (SpliceSide × {x // evenW (2 ^ m) x} × {x // evenW (2 ^ m) x})),
      (∀ s ∈ L, s.2.1 ≠ s.2.2) →
      IsHamiltonianPair (L.foldl splice (basePair (2 ^ m) (by
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm))) →
      TotallyBalanced (2 ^ m) (L.foldl splice (basePair (2 ^ m) (by
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm))) →
      (2 ^ m - 2) * 2 ^ (2 ^ m - m - 1) + 1 ≤ L.length) ∧
  -- part 1 of Theorem 5.1 (Theorem 4.4 for n = 2^m): every Hamiltonian outcome has odd length
  (∀ m (hm : 2 ≤ m) (L : List (SpliceSide × {x // evenW (2 ^ m) x} × {x // evenW (2 ^ m) x})),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    IsHamiltonianPair (L.foldl splice (basePair (2 ^ m) (by
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm))) →
    L.length % 2 = 1)

def formal_claim_thm_general : Prop :=
  ((∀ m, 2 ≤ m → Even (kSpec m)) ∧
  ∀ m (hm : 2 ≤ m)
    (L : List (SpliceSide × {x // evenW (2 ^ m) x} × {x // evenW (2 ^ m) x})),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    IsHamiltonianPair (L.foldl splice (basePair (2 ^ m) (by
      calc 2 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm))) →
    TotallyBalanced (2 ^ m) (L.foldl splice (basePair (2 ^ m) (by
      calc 2 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm))) →
    kSpec m + 1 ≤ L.length) ∧
  (∀ m (hm : 2 ≤ m)
    (L : List (SpliceSide × {x // evenW (2 ^ m) x} × {x // evenW (2 ^ m) x})),
    (∀ s ∈ L, s.2.1 ≠ s.2.2) →
    IsHamiltonianPair (L.foldl splice (basePair (2 ^ m) (by
      calc 2 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm))) →
    Odd L.length)

theorem formal_claim_thm_general_holds : formal_claim_thm_general :=
  ⟨⟨kSpec_even, fun m hm L hne hH hB => splice_lower_bound_Qpow m hm L hne hH hB⟩,
    fun m hm L hne hH => hamiltonian_splice_count_odd (2 ^ m)
      (by
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm) L hne hH⟩

theorem intended_correspondence_thm_general :
    formal_claim_thm_general ↔ paper_claim_thm_general := by
  constructor
  · rintro ⟨⟨hev, hlb⟩, hodd⟩
    refine ⟨fun m hm => ⟨Nat.even_iff.mp (hev m hm), fun L hne hH hB => hlb m hm L hne hH hB⟩,
      fun m hm L hne hH => Nat.odd_iff.mp (hodd m hm L hne hH)⟩
  · exact fun _ => formal_claim_thm_general_holds

theorem paper_claim_thm_general_holds : paper_claim_thm_general :=
  intended_correspondence_thm_general.mp formal_claim_thm_general_holds

/-! ## Lock 11 — §5 opening sentence and Table 2 (`tab:general`)

Quote: "n divides 2^n if and only if n = 2^m"; Table 2: |E_n| = 8, 128, 32768; 2^n/n = 4, 32,
4096; k_spec = 4, 96, 28672; lower bounds 5, 97, 28673. -/

/-- Independent transcription of the paper statement (provenance below, checked by `scripts/verify-lock.sh`).
@paper: paper/hypercube-gassmann.tex
@sha256: cb69238995ec88ee9d4432877ced2edd44e1866c5577ce18f29e646741b456b9
@section: Section 5 opening and Table 2 (tab:general)
@quote: "$n$ divides $2^n$ if and only if $n = 2^m$"
@quote: "$2$ & $4$ & $8$ & $4$ & $4$ & even & $5$"
@quote: "$3$ & $8$ & $128$ & $32$ & $96$ & even & $97$"
@quote: "$4$ & $16$ & $32{,}768$ & $4{,}096$ & $28{,}672$ & even & $28{,}673$"
@quote: "realize the required odd parity. Thus $k \ge k_{\mathrm{spec}}(2^m) + 1$ ($5$ for $Q_4$,"
-/
def paper_claim_tab_general : Prop :=
  (∀ n : ℕ, n ∣ 2 ^ n ↔ ∃ m, n = 2 ^ m) ∧
  (Fintype.card {x // evenW 4 x} = 8 ∧ Fintype.card {x // evenW 8 x} = 128 ∧
    Fintype.card {x // evenW 16 x} = 32768) ∧
  (2 ^ 4 / 4 = 4 ∧ 2 ^ 8 / 8 = 32 ∧ 2 ^ 16 / 16 = 4096) ∧
  ((2 ^ 2 - 2) * 2 ^ (2 ^ 2 - 2 - 1) = 4 ∧ (2 ^ 3 - 2) * 2 ^ (2 ^ 3 - 3 - 1) = 96 ∧
    (2 ^ 4 - 2) * 2 ^ (2 ^ 4 - 4 - 1) = 28672) ∧
  -- lower bounds k_spec + 1 of the last column: 5, 97, 28673
  ((2 ^ 2 - 2) * 2 ^ (2 ^ 2 - 2 - 1) + 1 = 5 ∧ (2 ^ 3 - 2) * 2 ^ (2 ^ 3 - 3 - 1) + 1 = 97 ∧
    (2 ^ 4 - 2) * 2 ^ (2 ^ 4 - 4 - 1) + 1 = 28673)

def formal_claim_tab_general : Prop :=
  (∀ n : ℕ, n ∣ 2 ^ n ↔ ∃ m, n = 2 ^ m) ∧
  (∀ n ≥ 1, Fintype.card {x // evenW n x} = 2 ^ (n - 1)) ∧
  (2 ^ (4 - 1) = 8 ∧ 2 ^ (8 - 1) = 128 ∧ 2 ^ (16 - 1) = 32768 ∧
    2 ^ 4 / 4 = 4 ∧ 2 ^ 8 / 8 = 32 ∧ 2 ^ 16 / 16 = 4096) ∧
  (kSpec 2 = 4 ∧ kSpec 3 = 96 ∧ kSpec 4 = 28672) ∧
  (kSpec 2 + 1 = 5 ∧ kSpec 3 + 1 = 97 ∧ kSpec 4 + 1 = 28673)

theorem formal_claim_tab_general_holds : formal_claim_tab_general :=
  ⟨dvd_two_pow_self_iff, fun n hn => card_evenVertices n hn, general_table_values, kSpec_values,
    kSpec_lower_bound_values⟩

theorem intended_correspondence_tab_general :
    formal_claim_tab_general ↔ paper_claim_tab_general := by
  constructor
  · rintro ⟨hd, hc, ⟨h8, h128, h32768, d4, d32, d4096⟩, hk, -⟩
    refine ⟨hd, ⟨?_, ?_, ?_⟩, ⟨d4, d32, d4096⟩, hk, ?_⟩
    · rw [hc 4 (by norm_num)]; exact h8
    · rw [hc 8 (by norm_num)]; exact h128
    · rw [hc 16 (by norm_num)]; exact h32768
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · exact fun _ => formal_claim_tab_general_holds

theorem paper_claim_tab_general_holds : paper_claim_tab_general :=
  intended_correspondence_tab_general.mp formal_claim_tab_general_holds

end HypercubeGassmann.Semantics
