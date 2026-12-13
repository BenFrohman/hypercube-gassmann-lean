/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FinCases

/-!
# Stage 2: Minimal 5-Splice Construction of a Totally Balanced (4,4,4,4) Cycle on Q₄

1. Proves the **Parity Obstruction Theorem**: starting from 4 disjoint copies of the
   Stage 1 cycle (0 → 1 → 3 → 2), any even number of elementary matching face-splices
   (in particular 4) leaves sign (P|_E) = 1 and therefore cannot produce a Hamiltonian
   cycle on Q₄ (which requires an 8-cycle on the even bipartition E, with sign = -1).
2. Applies 5 explicit involution-conjugation face-splices (τ₁..τ₅) to (M₁⁰, M₂⁰) and
   verifies that the resulting alternating walk visits all 16 vertices of Q₄ along valid
   single-bit edges with exact (4, 4, 4, 4) coordinate flip balance.
-/

namespace HypercubeGassmann.Stage2

open Equiv

/-! ### Part 1: Even-Bipartition Parity Obstruction in Perm (Fin 8) -/

/-- Left (M₂) or right (M₁) multiplication of P|_E by an even-vertex transposition. -/
inductive SpliceSide where
  | left
  | right

/-- One elementary face-splice acting on P|_E. -/
def applySplice {α : Type*} [DecidableEq α]
    (P : Perm α) (s : SpliceSide × α × α) : Perm α :=
  match s with
  | (.left,  a, b) => swap a b * P
  | (.right, a, b) => P * swap a b

/-- Every sequence of k non-degenerate face-splices flips the sign of P₀ by (-1)^k. -/
theorem sign_applySplices {α : Type*} [Fintype α] [DecidableEq α]
    (P₀ : Perm α) :
    ∀ (splices : List (SpliceSide × α × α)),
      (∀ s ∈ splices, s.2.1 ≠ s.2.2) →
      Perm.sign (splices.foldl applySplice P₀) =
        (-1 : ℤˣ) ^ splices.length * Perm.sign P₀ := by
  intro splices
  induction splices generalizing P₀ with
  | nil =>
    intro _
    simp
  | cons hd tl ih =>
    intro hne
    have hhd : hd.2.1 ≠ hd.2.2 := hne hd (by simp)
    have htl : ∀ s ∈ tl, s.2.1 ≠ s.2.2 := fun s hs => hne s (by simp [hs])
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (applySplice P₀ hd) htl]
    rcases hd with ⟨side, a, b⟩
    cases side with
    | left =>
      simp only [applySplice, map_mul, Perm.sign_swap hhd]
      rw [← mul_assoc, pow_succ]
    | right =>
      simp only [applySplice, map_mul, Perm.sign_swap hhd]
      rw [mul_comm (Perm.sign P₀) (-1 : ℤˣ), ← mul_assoc, pow_succ]

/-- Indexing the 8 even-weight vertices of Q₄:
    0↦0, 1↦3, 2↦5, 3↦6, 4↦9, 5↦10, 6↦12, 7↦15. -/
def evenVert : Fin 8 → Nat
  | 0 => 0  | 1 => 3  | 2 => 5  | 3 => 6
  | 4 => 9  | 5 => 10 | 6 => 12 | 7 => 15

/-- Induced even-vertex permutation of the 4 disjoint copies of (0 → 1 → 3 → 2):
    x ↦ x ⊕ 3, i.e., (0 3)(5 6)(9 10)(12 15). -/
def P_base_even : Perm (Fin 8) :=
  swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7

theorem sign_P_base_even : Perm.sign P_base_even = 1 := by
  simp only [P_base_even, map_mul, Perm.sign_swap (by decide : (0 : Fin 8) ≠ 1),
    Perm.sign_swap (by decide : (2 : Fin 8) ≠ 3), Perm.sign_swap (by decide : (4 : Fin 8) ≠ 5),
    Perm.sign_swap (by decide : (6 : Fin 8) ≠ 7)]
  decide

/-- **PARITY OBSTRUCTION COROLLARY**: No sequence of 4 face-splices can turn the
    4-copy base state P_base_even into any odd permutation (such as an 8-cycle on E). -/
theorem no_four_splice_hamiltonian
    (splices : List (SpliceSide × Fin 8 × Fin 8))
    (hlen : splices.length = 4)
    (hne : ∀ s ∈ splices, s.2.1 ≠ s.2.2)
    (H : Perm (Fin 8))
    (hOdd : Perm.sign H = -1) :
    splices.foldl applySplice P_base_even ≠ H := by
  intro hEq
  have hSign := sign_applySplices P_base_even splices hne
  rw [hEq, hOdd, hlen, sign_P_base_even] at hSign
  exact (by decide : (-1 : ℤˣ) ≠ (-1 : ℤˣ) ^ 4 * 1) hSign

/-- General form: no even number of face-splices reaches an odd permutation. -/
theorem no_even_splice_hamiltonian
    (splices : List (SpliceSide × Fin 8 × Fin 8))
    (hlen : Even splices.length)
    (hne : ∀ s ∈ splices, s.2.1 ≠ s.2.2)
    (H : Perm (Fin 8))
    (hOdd : Perm.sign H = -1) :
    splices.foldl applySplice P_base_even ≠ H := by
  intro hEq
  have hSign := sign_applySplices P_base_even splices hne
  rw [hEq, hOdd, hlen.neg_one_pow, sign_P_base_even] at hSign
  exact (by decide : (-1 : ℤˣ) ≠ 1 * 1) hSign

/-! ### Part 2: Explicit 5-Splice Involution Construction on Q₄ -/

/-- Bitwise XOR on Fin 16. -/
def xorF (x : Fin 16) (m : Nat) : Fin 16 :=
  ⟨(x.val ^^^ m) % 16, Nat.mod_lt _ (by decide)⟩

/-- Elementary transposition (a b) on Fin 16, as a pure conditional. -/
def tau (a b : Fin 16) (x : Fin 16) : Fin 16 :=
  if x = a then b else if x = b then a else x

/-- Base Bit-0 matching M₁⁰ : x ↦ x ⊕ 1. -/
def M1_base (x : Fin 16) : Fin 16 := xorF x 1

/-- Base Bit-1 matching M₂⁰ : x ↦ x ⊕ 2. -/
def M2_base (x : Fin 16) : Fin 16 := xorF x 2

/-- M₁ = (τ₃ τ₂ τ₁) M₁⁰ (τ₁ τ₂ τ₃) with τ₁ = (0 5), τ₂ = (9 12), τ₃ = (6 15). -/
def M1_final (x : Fin 16) : Fin 16 :=
  tau 6 15 (tau 9 12 (tau 0 5 (M1_base (tau 0 5 (tau 9 12 (tau 6 15 x))))))

/-- M₂ = (τ₅ τ₄) M₂⁰ (τ₄ τ₅) with τ₄ = (0 10), τ₅ = (12 15). -/
def M2_final (x : Fin 16) : Fin 16 :=
  tau 12 15 (tau 0 10 (M2_base (tau 0 10 (tau 12 15 x))))

/-- A Q₄ edge flips exactly one bit: Δ ∈ {1, 2, 4, 8}. -/
def isQ4EdgeS2 (d : Nat) : Bool :=
  d == 1 || d == 2 || d == 4 || d == 8

/-- Both spliced matchings remain fixed-point-free involutions whose every pair is a
    Q₄ edge (perfect matchings of Q₄). -/
theorem M1_M2_valid_matchings :
    (∀ x : Fin 16, M1_final (M1_final x) = x ∧ M1_final x ≠ x ∧
      isQ4EdgeS2 (x.val ^^^ (M1_final x).val) = true) ∧
    (∀ x : Fin 16, M2_final (M2_final x) = x ∧ M2_final x ≠ x ∧
      isQ4EdgeS2 (x.val ^^^ (M2_final x).val) = true) := by
  decide

/-- Alternating walk: apply M₁ on odd steps, M₂ on even steps. -/
def altWalk : Nat → Fin 16 → Bool → List Nat
  | 0, _, _ => []
  | n + 1, x, b => x.val :: altWalk n (if b then M1_final x else M2_final x) (!b)

/-- The 16-vertex alternating (M₁, M₂) walk from 0. -/
def balancedCycleQ4 : List Nat := altWalk 16 0 true

theorem balancedCycleQ4_explicit :
    balancedCycleQ4 = [0, 4, 6, 14, 15, 7, 5, 1, 3, 2, 10, 11, 9, 13, 12, 8] := by
  decide

/-- The 17th step of the alternating walk returns to the start vertex 0. -/
theorem balancedCycleQ4_closes :
    altWalk 17 0 true = balancedCycleQ4 ++ [0] := by
  decide

/-- Cyclic XOR transitions of the walk (including the closing edge 8 → 0). -/
def balancedTransitions : List Nat :=
  List.zipWith (· ^^^ ·) balancedCycleQ4 (balancedCycleQ4.rotate 1)

theorem balancedTransitions_eq :
    balancedTransitions = [4, 2, 8, 1, 8, 2, 4, 2, 1, 8, 1, 2, 4, 1, 4, 8] := by
  rw [balancedTransitions, balancedCycleQ4_explicit]; decide

/-- Hamiltonian: 16 distinct vertices covering all of V(Q₄), every cyclic step a Q₄ edge. -/
theorem balancedCycleQ4_is_hamiltonian :
    balancedCycleQ4.length = 16 ∧ balancedCycleQ4.Nodup ∧
    (∀ v ∈ List.range 16, v ∈ balancedCycleQ4) ∧
    balancedTransitions.all isQ4EdgeS2 = true := by
  rw [balancedTransitions_eq, balancedCycleQ4_explicit]; decide

/-- Exact (4, 4, 4, 4) coordinate flip balance across Bits 0, 1, 2, and 3. -/
theorem balancedCycleQ4_totally_balanced :
    balancedTransitions.count 1 = 4 ∧
    balancedTransitions.count 2 = 4 ∧
    balancedTransitions.count 4 = 4 ∧
    balancedTransitions.count 8 = 4 := by
  rw [balancedTransitions_eq]; decide

/-! ### Bridge: the five splices in Perm (Fin 8) realize the explicit construction -/

/-- The five face-splices in even-vertex indices (via evenVert):
    τ₁ = (0 5), τ₂ = (9 12), τ₃ = (6 15) act on the right (M₁ conjugations),
    τ₄ = (0 10), τ₅ = (12 15) act on the left (M₂ conjugations). -/
def fiveSplicesEven : List (SpliceSide × Fin 8 × Fin 8) :=
  [(.right, 0, 2), (.right, 4, 6), (.right, 3, 7), (.left, 0, 5), (.left, 6, 7)]

/-- Embedding of the even bipartition E = {0, 3, 5, 6, 9, 10, 12, 15} into V(Q₄). -/
def evenEmb : Fin 8 → Fin 16
  | 0 => 0  | 1 => 3  | 2 => 5  | 3 => 6
  | 4 => 9  | 5 => 10 | 6 => 12 | 7 => 15

theorem evenEmb_val (i : Fin 8) : (evenEmb i).val = evenVert i := by
  fin_cases i <;> rfl

/-- **Bridge theorem**: the 5-splice permutation P5 on Fin 8 is odd and is exactly the
    even-bipartition return map M₂ ∘ M₁ of the explicit 16-vertex matchings. -/
theorem induced_even_walk_eq :
    let P5 := fiveSplicesEven.foldl applySplice P_base_even
    Perm.sign P5 = -1 ∧
    ∀ i : Fin 8, M2_final (M1_final (evenEmb i)) = evenEmb (P5 i) := by
  refine ⟨?_, ?_⟩
  · rw [sign_applySplices P_base_even fiveSplicesEven (by decide), sign_P_base_even]
    decide
  · intro i
    fin_cases i <;> decide

/-- The induced return map is the explicit 8-cycle (0 6 15 5 3 10 9 12) on E. -/
theorem induced_even_cycle :
    List.map (fun i => evenVert ((fiveSplicesEven.foldl applySplice P_base_even) i))
      [0, 3, 7, 2, 1, 5, 4, 6] = [6, 15, 5, 3, 10, 9, 12, 0] := by
  decide

end HypercubeGassmann.Stage2
