/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HypercubeGassmann.Stage2BalancedQ4
import HypercubeGassmann.Stage3GeneralParity
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Card

/-!
# Stages 1 & 2: Involution-Generated C₄ and Totally Balanced (4,4,4,4) Cycle on Q₄

- Stage 1: Formalizes bcds_H1 σa = (0 1)(2 3), σb = (1 2)(4 5) in Perm (Fin 7),
  proves (σa * σb)^4 = 1, and proves the restricted orbit [0, 1, 3, 2] is a
  (2, 2)-balanced Hamiltonian cycle on Q₂.
- Stage 2: Embeds the Q₂ × Q₂ torus via orbit4 and verifies a 16-vertex
  Hamiltonian cycle on Q₄ with exact (4, 4, 4, 4) bit-flip balance.
- The minimal 5-splice construction and the bipartition parity obstruction live in
  `HypercubeGassmann/Stage2BalancedQ4.lean` (namespace `HypercubeGassmann.Stage2`).
- Stage 3, the parity obstruction on arbitrary Q_{2^m}, lives in
  `HypercubeGassmann/Stage3GeneralParity.lean` (namespace `HypercubeGassmann.Stage3`).
-/

namespace HypercubeGassmann

open Equiv

/-! ### Stage 1: Involution Generator in Perm (Fin 7) -/

/-- The two generating involutions in `Perm (Fin 7)`. -/
structure GassmannGenerators where
  σa : Perm (Fin 7)
  σb : Perm (Fin 7)

/-- The `bcds_H1` generators: σa = (0 1)(2 3) and σb = (1 2)(4 5) in S₇. -/
def bcds_H1 : GassmannGenerators where
  σa := swap 0 1 * swap 2 3
  σb := swap 1 2 * swap 4 5

private lemma pow_two_eq {G : Type*} [Monoid G] (g : G) :
    g ^ 2 = g * g := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, pow_succ, pow_one]

private lemma pow_three_eq {G : Type*} [Monoid G] (g : G) :
    g ^ 3 = g * g * g := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two_eq]

private lemma pow_four_eq {G : Type*} [Monoid G] (g : G) :
    g ^ 4 = g * g * g * g := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, pow_three_eq]

/-- The exact 4-cycle orbit 0 → 1 → 3 → 2 → 0 of P = σa * σb. -/
theorem bcds_H1_orbit_steps :
    let P := bcds_H1.σa * bcds_H1.σb
    P 0 = 1 ∧ P 1 = 3 ∧ P 3 = 2 ∧ P 2 = 0 := by
  dsimp only
  simp only [bcds_H1, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  decide

/-- On the complement {4, 5, 6}, P = σa * σb transposes 4 ↔ 5 and fixes 6,
so P = (0 1 3 2)(4 5)(6). -/
theorem bcds_H1_complement_steps :
    let P := bcds_H1.σa * bcds_H1.σb
    P 4 = 5 ∧ P 5 = 4 ∧ P 6 = 6 := by
  dsimp only
  simp only [bcds_H1, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  decide

theorem bcds_H1_corner_order :
    ((bcds_H1.σa * bcds_H1.σb) ^ 4) 0 = 0 := by
  simp only [pow_four_eq, bcds_H1, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  decide

theorem bcds_H1_product_pow_four_eq_one :
    (bcds_H1.σa * bcds_H1.σb) ^ 4 = 1 := by
  ext x
  fin_cases x <;>
    simp only [pow_four_eq, bcds_H1, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, Equiv.swap_apply_def] <;>
    decide

/-- 2-bit XOR (symmetric difference of the two low bits). -/
def xor2 (x y : Nat) : Nat :=
  let b0 := ((x % 2) + (y % 2)) % 2
  let b1 := (((x / 2) % 2) + ((y / 2) % 2)) % 2
  b0 + 2 * b1

/-- A transition of Q₂ flips exactly one bit: Δ ∈ {1, 2}. -/
def isQ2Edge (d : Nat) : Bool :=
  d == 1 || d == 2

/-- Transitions of the orbit 0 → 1 → 3 → 2 → 0: bits 0, 1, 0, 1, i.e. (2, 2)-balanced. -/
theorem bcds_H1_Q2_balanced :
    let P := fun (x : Fin 7) => (bcds_H1.σa * bcds_H1.σb) x
    [ xor2 (0 : Fin 7).val (P 0).val,
      xor2 (1 : Fin 7).val (P 1).val,
      xor2 (3 : Fin 7).val (P 3).val,
      xor2 (2 : Fin 7).val (P 2).val ] = [1, 2, 1, 2] ∧
    [1, 2, 1, 2].all isQ2Edge = true := by
  dsimp only
  simp only [bcds_H1, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  decide

/-! ### Exact order of P and the dihedral group ⟨σa, σb⟩ of order 8 -/

/-- The exact order of P = σa * σb is 4. -/
theorem bcds_H1_orderOf_eq_four : orderOf (bcds_H1.σa * bcds_H1.σb) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨bcds_H1_product_pow_four_eq_one, ?_⟩
  intro k hk hpos
  interval_cases k
  · intro h
    have h0 := congrArg (fun g : Perm (Fin 7) => g 0) h
    simp only [pow_one, bcds_H1, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def] at h0
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrArg (fun g : Perm (Fin 7) => g 0) h
    simp only [pow_two_eq, bcds_H1, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def] at h0
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrArg (fun g : Perm (Fin 7) => g 0) h
    simp only [pow_three_eq, bcds_H1, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def] at h0
    exact absurd h0 (by decide)

theorem bcds_H1_sigma_a_sq : bcds_H1.σa ^ 2 = 1 := by
  ext x
  fin_cases x <;>
    simp only [pow_two_eq, bcds_H1, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def] <;> decide

theorem bcds_H1_sigma_b_sq : bcds_H1.σb ^ 2 = 1 := by
  ext x
  fin_cases x <;>
    simp only [pow_two_eq, bcds_H1, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def] <;> decide

/-- Dihedral relation: σa P σa = P⁻¹. -/
theorem bcds_H1_dihedral_relation :
    bcds_H1.σa * (bcds_H1.σa * bcds_H1.σb) * bcds_H1.σa =
      (bcds_H1.σa * bcds_H1.σb)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  ext x
  fin_cases x <;>
    simp only [bcds_H1, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def] <;> decide

/-- The eight elements 1, P, P², P³, σa, σa P, σa P², σa P³. -/
def dihedralElems : List (Perm (Fin 7)) :=
  let a := bcds_H1.σa
  let P := bcds_H1.σa * bcds_H1.σb
  [1, P, P * P, P * P * P, a, a * P, a * (P * P), a * (P * P * P)]

/-- Faithful computable code of a permutation of Fin 7: its list of values. -/
def permCode (g : Perm (Fin 7)) : List (Fin 7) := [g 0, g 1, g 2, g 3, g 4, g 5, g 6]

theorem permCode_injective : Function.Injective permCode := by
  intro g h hgh
  simp only [permCode, List.cons.injEq, and_true] at hgh
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hgh
  ext x
  fin_cases x
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2
  · exact congrArg Fin.val h3
  · exact congrArg Fin.val h4
  · exact congrArg Fin.val h5
  · exact congrArg Fin.val h6

theorem permCode_getD (g : Perm (Fin 7)) (y : Fin 7) : (permCode g).getD y.val 0 = g y := by
  fin_cases y <;> rfl

/-- Composition read off from the codes. -/
def composeCode (c d : List (Fin 7)) : List (Fin 7) := d.map (fun y => c.getD y.val 0)

theorem permCode_mul (g h : Perm (Fin 7)) :
    permCode (g * h) = composeCode (permCode g) (permCode h) := by
  simp only [composeCode, permCode_getD]
  simp only [permCode, List.map_cons, List.map_nil, Equiv.Perm.mul_apply]

theorem mem_dihedralElems_iff (g : Perm (Fin 7)) :
    g ∈ dihedralElems ↔ permCode g ∈ dihedralElems.map permCode :=
  (List.mem_map_of_injective permCode_injective).symm

/-- The codes of the eight elements, computed. -/
theorem dihedralElems_codes : dihedralElems.map permCode =
    [[0, 1, 2, 3, 4, 5, 6], [1, 3, 0, 2, 5, 4, 6], [3, 2, 1, 0, 4, 5, 6],
     [2, 0, 3, 1, 5, 4, 6], [1, 0, 3, 2, 4, 5, 6], [0, 2, 1, 3, 5, 4, 6],
     [2, 3, 0, 1, 4, 5, 6], [3, 1, 2, 0, 5, 4, 6]] := by
  simp only [dihedralElems, List.map_cons, List.map_nil, permCode, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply, bcds_H1, Equiv.swap_apply_def]
  decide

theorem dihedralElems_mul_closed :
    ∀ g ∈ dihedralElems, ∀ h ∈ dihedralElems, g * h ∈ dihedralElems := by
  have key : ∀ c ∈ dihedralElems.map permCode, ∀ d ∈ dihedralElems.map permCode,
      composeCode c d ∈ dihedralElems.map permCode := by
    rw [dihedralElems_codes]; decide
  intro g hg h hh
  rw [mem_dihedralElems_iff, permCode_mul]
  exact key _ (List.mem_map_of_mem hg) _ (List.mem_map_of_mem hh)

theorem dihedralElems_pow_four :
    ∀ g ∈ dihedralElems, g * (g * g * g) = 1 := by
  have key : ∀ c ∈ dihedralElems.map permCode,
      composeCode c (composeCode (composeCode c c) c) = [0, 1, 2, 3, 4, 5, 6] := by
    rw [dihedralElems_codes]; decide
  intro g hg
  apply permCode_injective
  rw [permCode_mul, permCode_mul, permCode_mul, key _ (List.mem_map_of_mem hg)]
  rfl

theorem dihedralElems_inv_closed :
    ∀ g ∈ dihedralElems, g⁻¹ ∈ dihedralElems := by
  intro g hg
  rw [inv_eq_of_mul_eq_one_right (dihedralElems_pow_four g hg)]
  exact dihedralElems_mul_closed _ (dihedralElems_mul_closed _ hg _ hg) _ hg

theorem dihedralElems_nodup : dihedralElems.Nodup := by
  have key : (dihedralElems.map permCode).Nodup := by
    rw [dihedralElems_codes]; decide
  exact List.Nodup.of_map _ key

/-- The subgroup with carrier the eight listed elements. -/
def dihedralSubgroup : Subgroup (Perm (Fin 7)) where
  carrier := {g | g ∈ dihedralElems}
  mul_mem' := fun ha hb => dihedralElems_mul_closed _ ha _ hb
  one_mem' := by simp [dihedralElems]
  inv_mem' := fun ha => dihedralElems_inv_closed _ ha

theorem closure_eq_dihedralSubgroup :
    Subgroup.closure {bcds_H1.σa, bcds_H1.σb} = dihedralSubgroup := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    show g ∈ dihedralElems
    rw [mem_dihedralElems_iff, dihedralElems_codes]
    rcases hg with rfl | rfl <;>
      simp only [permCode, bcds_H1, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> decide
  · intro g hg
    have hg' : g ∈ dihedralElems := hg
    have ha : bcds_H1.σa ∈ Subgroup.closure {bcds_H1.σa, bcds_H1.σb} :=
      Subgroup.subset_closure (by simp)
    have hb : bcds_H1.σb ∈ Subgroup.closure {bcds_H1.σa, bcds_H1.σb} :=
      Subgroup.subset_closure (by simp)
    have hP := Subgroup.mul_mem _ ha hb
    have hP2 := Subgroup.mul_mem _ hP hP
    have hP3 := Subgroup.mul_mem _ hP2 hP
    simp only [dihedralElems, List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact hP
    · exact hP2
    · exact hP3
    · exact ha
    · exact Subgroup.mul_mem _ ha hP
    · exact Subgroup.mul_mem _ ha hP2
    · exact Subgroup.mul_mem _ ha hP3

/-- ⟨σa, σb⟩ has exactly 8 elements. -/
theorem bcds_H1_closure_card :
    Nat.card (Subgroup.closure ({bcds_H1.σa, bcds_H1.σb} : Set (Perm (Fin 7)))) = 8 := by
  rw [closure_eq_dihedralSubgroup]
  have hset : (dihedralSubgroup : Set (Perm (Fin 7))) = ↑dihedralElems.toFinset := by
    ext g; simp [dihedralSubgroup]
  rw [show Nat.card dihedralSubgroup = Nat.card (dihedralSubgroup : Set (Perm (Fin 7))) from rfl,
    hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup dihedralElems_nodup]
  rfl

/-- ⟨σa, σb⟩ is dihedral of order 8: two involutions whose product has order 4,
    with σa P σa = P⁻¹, generating a group of exactly 8 elements. -/
theorem bcds_H1_dihedral_order_eight :
    bcds_H1.σa ^ 2 = 1 ∧ bcds_H1.σb ^ 2 = 1 ∧
    orderOf (bcds_H1.σa * bcds_H1.σb) = 4 ∧
    bcds_H1.σa * (bcds_H1.σa * bcds_H1.σb) * bcds_H1.σa = (bcds_H1.σa * bcds_H1.σb)⁻¹ ∧
    Nat.card (Subgroup.closure ({bcds_H1.σa, bcds_H1.σb} : Set (Perm (Fin 7)))) = 8 :=
  ⟨bcds_H1_sigma_a_sq, bcds_H1_sigma_b_sq, bcds_H1_orderOf_eq_four,
    bcds_H1_dihedral_relation, bcds_H1_closure_card⟩

/-! ### Bridge: the orbit lookup table g = (P⁰(0), P¹(0), P²(0), P³(0)) -/

/-- The orbit of 0 under P = σa * σb: `[P⁰ 0, P¹ 0, P² 0, P³ 0]` as naturals. -/
def orbit4 : List Nat :=
  (List.range 4).map (fun i => (((bcds_H1.σa * bcds_H1.σb) ^ i) 0).val)

/-- Lookup table g : ℤ₄ → {0, 1, 2, 3}. -/
def g4 : List Nat := [0, 1, 3, 2]

/-- The algebraically generated orbit equals the lookup table (0, 1, 3, 2). -/
theorem orbit4_eq_g4 : orbit4 = g4 := by
  simp only [orbit4, g4, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, pow_zero, pow_one,
    pow_two_eq, pow_three_eq, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
    bcds_H1, Equiv.swap_apply_def]
  decide

/-! ### Stage 2: Torus lift Φ(r, c) = 4 g(r) + g(c) onto Q₄ -/

/-- The cyclic sequence 𝒯 of 16 torus coordinates in ℤ₄ × ℤ₄. -/
def torusPath : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (1, 2), (0, 2), (0, 3),
   (3, 3), (3, 2), (3, 1), (3, 0), (2, 0), (2, 3), (1, 3), (1, 0)]

/-- Each of the 16 pairs of ℤ₄ × ℤ₄ appears exactly once in 𝒯. -/
theorem torusPath_nodup :
    torusPath.length = 16 ∧ torusPath.Nodup ∧
    (∀ r ∈ List.range 4, ∀ c ∈ List.range 4, (r, c) ∈ torusPath) := by
  decide

/-- Product torus embedding Φ(r, c) = 4 g(r) + g(c), using the generated orbit. -/
def q4Vertex (p : Nat × Nat) : Nat :=
  4 * orbit4.getD p.1 0 + orbit4.getD p.2 0

/-- The same embedding read from the lookup table g4. -/
def q4VertexFast (p : Nat × Nat) : Nat :=
  4 * g4.getD p.1 0 + g4.getD p.2 0

/-- The image Φ(𝒯) ⊆ V(Q₄). -/
def q4Cycle : List Nat :=
  torusPath.map q4Vertex

theorem q4Cycle_eq :
    q4Cycle = [0, 1, 5, 13, 15, 7, 3, 2, 10, 11, 9, 8, 12, 14, 6, 4] := by
  have h : q4Vertex = q4VertexFast := by
    funext p
    simp only [q4Vertex, q4VertexFast, orbit4_eq_g4]
  rw [q4Cycle, h]
  decide

/-- Cyclic left rotation by one position. -/
def rotateOne (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | x :: xs => xs ++ [x]

def q4Transitions : List Nat :=
  List.zipWith Nat.xor q4Cycle (rotateOne q4Cycle)

def isQ4Edge (d : Nat) : Bool :=
  d == 1 || d == 2 || d == 4 || d == 8

theorem q4Cycle_length : q4Cycle.length = 16 := by
  rw [q4Cycle_eq]; decide

theorem q4Cycle_nodup : q4Cycle.Nodup := by
  rw [q4Cycle_eq]; decide

/-- Every vertex 0..15 of Q₄ is visited. -/
theorem q4Cycle_covers_Q4 :
    (List.range 16).all (fun v => q4Cycle.contains v) = true := by
  rw [q4Cycle_eq]; decide

/-- Explicit cyclic XOR transition sequence (including wrap-around 4 → 0). -/
theorem q4Transitions_eq :
    q4Transitions = [1, 4, 8, 2, 8, 4, 1, 8, 1, 2, 1, 4, 2, 8, 2, 4] := by
  rw [q4Transitions, q4Cycle_eq]; decide

/-- Every step (including the closing edge 4 → 0) flips exactly one bit. -/
theorem q4Cycle_all_valid_edges :
    q4Transitions.all isQ4Edge = true := by
  rw [q4Transitions_eq]; decide

/-- Exact (4, 4, 4, 4) coordinate flip balance across Bits 0, 1, 2, and 3. -/
theorem q4Cycle_totally_balanced :
    q4Transitions.count 1 = 4 ∧
    q4Transitions.count 2 = 4 ∧
    q4Transitions.count 4 = 4 ∧
    q4Transitions.count 8 = 4 := by
  rw [q4Transitions_eq]; decide

/-! ### Geometric reading of σa, σb on Q₂ and the reflected Gray code on Q₄ -/

/-- On V(Q₂) = {0, 1, 2, 3}, σa is the full Bit-0 matching x ↦ x ⊕ 1, and σb restricts
    to the transposition (1 2) of the two antipodal corners 1 = 01₂ and 2 = 10₂. -/
theorem bcds_H1_sigma_actions :
    ((bcds_H1.σa 0).val = 0 ^^^ 1 ∧ (bcds_H1.σa 1).val = 1 ^^^ 1 ∧
      (bcds_H1.σa 2).val = 2 ^^^ 1 ∧ (bcds_H1.σa 3).val = 3 ^^^ 1) ∧
    (bcds_H1.σb 0 = 0 ∧ bcds_H1.σb 1 = 2 ∧ bcds_H1.σb 2 = 1 ∧ bcds_H1.σb 3 = 3) := by
  simp only [bcds_H1, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  decide

/-- The standard binary-reflected Gray code on Q₄: k ↦ k ⊕ ⌊k/2⌋. -/
def reflectedGray4 : List Nat := (List.range 16).map (fun k => k ^^^ (k / 2))

/-- Cyclic transitions of the reflected Gray code. -/
def reflectedGray4Transitions : List Nat :=
  List.zipWith Nat.xor reflectedGray4 (rotateOne reflectedGray4)

/-- The reflected Gray code is a Hamiltonian cycle of Q₄ with skewed spectrum (8, 4, 2, 2). -/
theorem reflectedGray4_spectrum :
    reflectedGray4.length = 16 ∧ reflectedGray4.Nodup ∧
    reflectedGray4Transitions.all isQ4Edge = true ∧
    reflectedGray4Transitions.count 1 = 8 ∧ reflectedGray4Transitions.count 2 = 4 ∧
    reflectedGray4Transitions.count 4 = 2 ∧ reflectedGray4Transitions.count 8 = 2 := by
  decide

/-- Under Φ(r, c) = 4 g(r) + g(c), horizontal torus steps c → c+1 flip Bit 0 (c even)
    or Bit 1 (c odd), and vertical steps r → r+1 flip Bit 2 (r even) or Bit 3 (r odd). -/
theorem torus_edge_directions :
    ∀ r < 4, ∀ c < 4,
      q4VertexFast (r, (c + 1) % 4) ^^^ q4VertexFast (r, c) = (if c % 2 = 0 then 1 else 2) ∧
      q4VertexFast ((r + 1) % 4, c) ^^^ q4VertexFast (r, c) = (if r % 2 = 0 then 4 else 8) := by
  decide

end HypercubeGassmann
