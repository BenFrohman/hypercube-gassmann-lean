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

end HypercubeGassmann
