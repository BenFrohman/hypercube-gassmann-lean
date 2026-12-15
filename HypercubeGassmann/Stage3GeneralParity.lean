/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring

/-!
# Stage 3: Generalization of the Parity Obstruction to Arbitrary Q_{2^m}

* `sign_applySplices`: k non-degenerate face-splices multiply the sign by (-1)^k
  (for permutations of an arbitrary finite type).
* `base_sign_Qn`: the base return map on the even bipartition of Q_n, a product
  of 2^(n-2) disjoint transpositions, is even for n ≥ 3.
* `hamiltonian_sign_Qn`: a single 2^(n-1)-cycle has sign -1 for n ≥ 2.
* `no_even_splice_hamiltonian`: an even number of splices never turns an even
  permutation into an odd one.
* `kSpec` m = (2^m - 2) · 2^(2^m - m - 1) is the spectrum-minimal splice count on
  Q_{2^m}; it is even for every m ≥ 2 (`kSpec_even`), so
  `no_kSpec_splice_hamiltonian` shows that exactly kSpec m splices never suffice.
-/

namespace HypercubeGassmann.Stage3

open Equiv

/-- Left (M₂ conjugation) or right (M₁ conjugation) multiplication on P|_E. -/
inductive SpliceSide where
  | left
  | right

/-- One elementary face-splice acting on P|_E. -/
def applySplice {α : Type*} [DecidableEq α]
    (P : Perm α) (s : SpliceSide × α × α) : Perm α :=
  match s with
  | (.left,  a, b) => swap a b * P
  | (.right, a, b) => P * swap a b

/-- Every sequence of k non-degenerate face-splices multiplies Perm.sign P₀ by (-1)^k. -/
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

/-- The base return map on E_n (2^(n-2) disjoint transpositions) is even for n ≥ 3. -/
theorem base_sign_Qn (n : Nat) (hn : 3 ≤ n) : (-1 : ℤˣ) ^ (2 ^ (n - 2)) = 1 := by
  have h : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, mul_comm]
  rw [h, pow_mul]
  simp

/-- A single 2^(n-1)-cycle on E_n has sign (-1)^(2^(n-1) - 1) = -1 for n ≥ 2. -/
theorem hamiltonian_sign_Qn (n : Nat) (hn : 2 ≤ n) :
    (-1 : ℤˣ) ^ (2 ^ (n - 1) - 1) = -1 := by
  have h : 2 ^ (n - 1) - 1 = 2 * (2 ^ (n - 2) - 1) + 1 := by
    have hp : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
    omega
  rw [h, pow_succ, pow_mul]
  simp

/-- No even number of non-degenerate face-splices turns an even permutation into an odd one. -/
theorem no_even_splice_hamiltonian {α : Type*} [Fintype α] [DecidableEq α]
    (P₀ H : Perm α) (hP₀ : Perm.sign P₀ = 1) (hH : Perm.sign H = -1)
    (splices : List (SpliceSide × α × α))
    (hlen : Even splices.length)
    (hne : ∀ s ∈ splices, s.2.1 ≠ s.2.2) :
    splices.foldl applySplice P₀ ≠ H := by
  intro hEq
  have hSign := sign_applySplices P₀ splices hne
  rw [hEq, hH, hlen.neg_one_pow, hP₀] at hSign
  exact (by decide : (-1 : ℤˣ) ≠ 1 * 1) hSign

/-- Spectrum-minimal splice count on Q_{2^m}: (n - 2)/2 · 2^n/n with n = 2^m. -/
def kSpec (m : Nat) : Nat := (2 ^ m - 2) * 2 ^ (2 ^ m - m - 1)

/-- Edge budget: kSpec m splices insert 2 · kSpec m = (2^m - 2) · 2^(2^m - m) edges,
    i.e. 2^n / n = 2^(n-m) edges on each of the n - 2 = 2^m - 2 new axes. -/
theorem kSpec_edge_budget (m : Nat) (hm : 2 ≤ m) :
    2 * kSpec m = (2 ^ m - 2) * 2 ^ (2 ^ m - m) := by
  have _hm := hm
  unfold kSpec
  have hlt : m < 2 ^ m := Nat.lt_two_pow_self
  have h : 2 ^ m - m = (2 ^ m - m - 1) + 1 := by omega
  conv_rhs => rw [h, pow_succ]
  ring

/-- kSpec m is even for all m ≥ 2 (4, 96, 28672, ...). -/
theorem kSpec_even (m : Nat) (hm : 2 ≤ m) : Even (kSpec m) := by
  unfold kSpec
  have h1 : 2 ^ m - 2 = 2 * (2 ^ (m - 1) - 1) := by
    have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      simp
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega
  rw [h1, mul_assoc, two_mul]
  exact ⟨(2 ^ (m - 1) - 1) * 2 ^ (2 ^ m - m - 1), rfl⟩

/-- **Stage 3 main theorem**: for every m ≥ 2, no sequence of exactly kSpec m
    non-degenerate face-splices turns an even base return map into an odd one
    (such as the single 2^(n-1)-cycle a Hamiltonian cycle of Q_{2^m} requires). -/
theorem no_kSpec_splice_hamiltonian {α : Type*} [Fintype α] [DecidableEq α]
    (m : Nat) (hm : 2 ≤ m)
    (P₀ H : Perm α) (hP₀ : Perm.sign P₀ = 1) (hH : Perm.sign H = -1)
    (splices : List (SpliceSide × α × α))
    (hlen : splices.length = kSpec m)
    (hne : ∀ s ∈ splices, s.2.1 ≠ s.2.2) :
    splices.foldl applySplice P₀ ≠ H := by
  apply no_even_splice_hamiltonian P₀ H hP₀ hH splices _ hne
  rw [hlen]
  exact kSpec_even m hm

theorem kSpec_values : kSpec 2 = 4 ∧ kSpec 3 = 96 ∧ kSpec 4 = 28672 := by
  decide

/-- The lower bounds of Table 2: kSpec m + 1 is 5, 97, 28673 for m = 2, 3, 4. -/
theorem kSpec_lower_bound_values : kSpec 2 + 1 = 5 ∧ kSpec 3 + 1 = 97 ∧ kSpec 4 + 1 = 28673 := by
  decide

end HypercubeGassmann.Stage3
