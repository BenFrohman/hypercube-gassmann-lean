/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HypercubeGassmann.Stage2BalancedQ4
import HypercubeGassmann.Stage3GeneralParity
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Minimality bridge: from matchings on Q_n to permutations of E_n, edge counting,
# and the end-to-end lower bound k ≥ kSpec m + 1 (k ≥ 5 on Q₄, attained)

General part (any finite type α with a decidable bipartition E):
* `IsBipMatching`: fixed-point-free involutions exchanging E and its complement.
* `returnMap`: the even return map (M₂ ∘ M₁)|_E as a permutation of E.
* `returnMap_splice_right` / `returnMap_splice_left`: conjugating M₁ (resp. M₂) by an
  even transposition τ multiplies the return map on the right (resp. left) by τ|_E.
* `hamiltonian_iff_returnMap_cycle`: the alternating (M₁, M₂) walk visits every vertex iff the
  return map is a single cycle through all of E; `hamiltonian_sign` gives its sign.
* `nonBaseEdges_foldl_le`: k splices create at most 2k edges outside a base direction set.

Hypercube part (α = Fin (2^n), E = even Hamming weight):
* `basePair`: M₁⁰(x) = x ⊕ 1, M₂⁰(x) = x ⊕ 2 (four parallel C₄ per Q₂-layer).
* `card_evenVertices`, `sign_returnMap_base`, `sign_returnMap_hamiltonian_Qn`.
* `nonBaseEdges_of_totallyBalanced`: a totally balanced pair on Q_{2^m} has 2 · kSpec m
  edges outside directions {1, 2}.
* `splice_lower_bound_Qpow`: every splice sequence from the base pair to a totally
  balanced Hamiltonian cycle of Q_{2^m} (m ≥ 2) has length ≥ kSpec m + 1.
* `five_is_exact_minimum_Q4`: on Q₄ the minimum is exactly 5.
-/

namespace HypercubeGassmann.Bridge

open Equiv Finset
open HypercubeGassmann.Stage3 (SpliceSide applySplice sign_applySplices kSpec kSpec_even
  kSpec_edge_budget)

/-! ## General bipartite matchings and the return map -/

section General

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A bipartite perfect matching for the bipartition (E, Eᶜ): an involution that
    exchanges the two sides (hence has no fixed points). -/
structure IsBipMatching (E : α → Prop) (M : Perm α) : Prop where
  invol : ∀ x, M (M x) = x
  flip : ∀ x, E (M x) ↔ ¬ E x

/-- A pair of bipartite perfect matchings. -/
structure MPair (E : α → Prop) where
  M1 : Perm α
  M2 : Perm α
  h1 : IsBipMatching E M1
  h2 : IsBipMatching E M2

variable {E : α → Prop} [DecidablePred E]

omit [Fintype α] [DecidableEq α] [DecidablePred E] in
theorem IsBipMatching.odd_of_even {M : Perm α} (hM : IsBipMatching E M) {x : α} (hx : E x) :
    ¬ E (M x) := fun h => (hM.flip x).1 h hx

omit [Fintype α] [DecidableEq α] [DecidablePred E] in
theorem IsBipMatching.even_of_odd {M : Perm α} (hM : IsBipMatching E M) {x : α} (hx : ¬ E x) :
    E (M x) := (hM.flip x).2 hx

/-- The even return map P|_E = (M₂ ∘ M₁)|_E. -/
def returnMap (p : MPair E) : Perm {x // E x} where
  toFun x := ⟨p.M2 (p.M1 x), p.h2.even_of_odd (p.h1.odd_of_even x.2)⟩
  invFun x := ⟨p.M1 (p.M2 x), p.h1.even_of_odd (p.h2.odd_of_even x.2)⟩
  left_inv x := Subtype.ext (by simp only [p.h2.invol, p.h1.invol])
  right_inv x := Subtype.ext (by simp only [p.h1.invol, p.h2.invol])

omit [Fintype α] [DecidableEq α] [DecidablePred E] in
theorem returnMap_val (p : MPair E) (x : {x // E x}) :
    (returnMap p x : α) = p.M2 (p.M1 x) := rfl

omit [Fintype α] [DecidablePred E] in
theorem swap_even_fix_odd (u v : {x // E x}) {y : α} (hy : ¬ E y) :
    swap (u : α) (v : α) y = y :=
  swap_apply_of_ne_of_ne (fun h => hy (h ▸ u.2)) (fun h => hy (h ▸ v.2))

omit [Fintype α] [DecidablePred E] in
theorem swap_even_preserves (u v : {x // E x}) (y : α) :
    E (swap (u : α) (v : α) y) ↔ E y := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact ⟨fun _ => u.2, fun _ => v.2⟩
  · subst h2; exact ⟨fun _ => v.2, fun _ => u.2⟩
  · exact Iff.rfl

omit [Fintype α] [DecidablePred E] in
theorem coe_swap_subtype (u v x : {x // E x}) :
    ((swap u v x : {x // E x}) : α) = swap (u : α) (v : α) (x : α) :=
  (Subtype.val_injective.swap_apply u v x).symm

omit [Fintype α] [DecidablePred E] in
/-- Conjugating a bipartite matching by an even transposition gives a bipartite matching. -/
theorem IsBipMatching.conj {M : Perm α} (hM : IsBipMatching E M) (u v : {x // E x}) :
    IsBipMatching E (swap (u : α) (v : α) * M * swap (u : α) (v : α)) where
  invol x := by
    simp only [Perm.mul_apply, swap_apply_self, hM.invol]
  flip x := by
    simp only [Perm.mul_apply]
    exact (swap_even_preserves u v _).trans ((hM.flip _).trans
      (not_congr (swap_even_preserves u v x)))

/-- One elementary face-splice of the pair: `.right` conjugates M₁, `.left` conjugates M₂. -/
def splice (p : MPair E) (s : SpliceSide × {x // E x} × {x // E x}) : MPair E :=
  match s with
  | (.right, u, v) =>
    ⟨swap (u : α) (v : α) * p.M1 * swap (u : α) (v : α), p.M2, p.h1.conj u v, p.h2⟩
  | (.left, u, v) =>
    ⟨p.M1, swap (u : α) (v : α) * p.M2 * swap (u : α) (v : α), p.h1, p.h2.conj u v⟩

omit [Fintype α] [DecidablePred E] in
/-- **Conjugation-splice theorem (M₁ side)**: M₁' = τ M₁ τ gives P'|_E = P|_E ∘ τ|_E. -/
theorem returnMap_splice_right (p : MPair E) (u v : {x // E x}) :
    returnMap (splice p (.right, u, v)) = returnMap p * swap u v := by
  refine Equiv.ext fun x => Subtype.ext ?_
  show p.M2 (swap (u : α) (v : α) (p.M1 (swap (u : α) (v : α) x))) =
    p.M2 (p.M1 ((swap u v x : {x // E x}) : α))
  rw [coe_swap_subtype]
  congr 1
  exact swap_even_fix_odd u v (p.h1.odd_of_even ((swap_even_preserves u v x).2 x.2))

omit [Fintype α] [DecidablePred E] in
/-- **Conjugation-splice theorem (M₂ side)**: M₂' = τ M₂ τ gives P'|_E = τ|_E ∘ P|_E. -/
theorem returnMap_splice_left (p : MPair E) (u v : {x // E x}) :
    returnMap (splice p (.left, u, v)) = swap u v * returnMap p := by
  refine Equiv.ext fun x => Subtype.ext ?_
  show swap (u : α) (v : α) (p.M2 (swap (u : α) (v : α) (p.M1 x))) =
    ((swap u v (returnMap p x) : {x // E x}) : α)
  rw [coe_swap_subtype, returnMap_val, swap_even_fix_odd u v (p.h1.odd_of_even x.2)]

omit [Fintype α] [DecidablePred E] in
/-- Splice sequences on matchings act on the return map exactly as `Stage3.applySplice`. -/
theorem returnMap_foldl (p : MPair E) (L : List (SpliceSide × {x // E x} × {x // E x})) :
    returnMap (L.foldl splice p) = L.foldl applySplice (returnMap p) := by
  induction L generalizing p with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    rcases hd with ⟨side, u, v⟩
    cases side with
    | left => exact returnMap_splice_left p u v
    | right => exact returnMap_splice_right p u v

/-- Sign after k non-degenerate splices. -/
theorem sign_returnMap_foldl (p : MPair E) (L : List (SpliceSide × {x // E x} × {x // E x}))
    (hne : ∀ s ∈ L, s.2.1 ≠ s.2.2) :
    Perm.sign (returnMap (L.foldl splice p)) =
      (-1 : ℤˣ) ^ L.length * Perm.sign (returnMap p) := by
  rw [returnMap_foldl]
  exact sign_applySplices _ L hne

/-! ### Alternating walks and Hamiltonicity -/

/-- The alternating walk x₀, f x₀, g (f x₀), … -/
def altWalkF (f g : α → α) (x0 : α) : ℕ → α
  | 0 => x0
  | k + 1 => if k % 2 = 0 then f (altWalkF f g x0 k) else g (altWalkF f g x0 k)

/-- The alternating (M₁, M₂) walk of a matching pair. -/
def altWalk (p : MPair E) (x0 : α) : ℕ → α := altWalkF p.M1 p.M2 x0

/-- M₁ ∪ M₂ is a single Hamiltonian cycle: the alternating walk from some even
    vertex visits every vertex. -/
def IsHamiltonianPair (p : MPair E) : Prop :=
  ∃ x0, E x0 ∧ ∀ y : α, ∃ k, altWalk p x0 k = y

omit [Fintype α] [DecidableEq α] [DecidablePred E] in
theorem altWalk_even_odd (p : MPair E) (x0 : {x // E x}) (i : ℕ) :
    altWalk p x0 (2 * i) = ((returnMap p ^ i) x0 : α) ∧
    altWalk p x0 (2 * i + 1) = p.M1 ((returnMap p ^ i) x0 : α) := by
  induction i with
  | zero =>
    refine ⟨rfl, ?_⟩
    show (if 0 % 2 = 0 then p.M1 (altWalk p x0 0) else p.M2 (altWalk p x0 0)) = _
    rw [if_pos rfl]; rfl
  | succ i ih =>
    have h2 : altWalk p x0 (2 * (i + 1)) = p.M2 (altWalk p x0 (2 * i + 1)) := by
      show altWalkF p.M1 p.M2 x0 (2 * i + 1 + 1) = _
      simp only [altWalkF]
      rw [if_neg (by omega)]; rfl
    have hR : ((returnMap p ^ (i + 1)) x0 : α) = p.M2 (p.M1 ((returnMap p ^ i) x0 : α)) := by
      rw [pow_succ', Perm.mul_apply, returnMap_val]
    refine ⟨by rw [h2, ih.2, hR], ?_⟩
    show altWalkF p.M1 p.M2 x0 (2 * (i + 1) + 1) = _
    simp only [altWalkF]
    rw [if_pos (by omega)]
    have h2' : altWalkF p.M1 p.M2 x0 (2 * (i + 1)) = ((returnMap p ^ (i + 1)) x0 : α) := by
      rw [hR, ← ih.2]; exact h2
    rw [h2']

/-- **Hamiltonian return-map theorem**: M₁ ∪ M₂ is a single Hamiltonian cycle iff the
    return map is a single cycle whose support is all of E. -/
theorem hamiltonian_iff_returnMap_cycle (p : MPair E) (hcard : 2 ≤ Fintype.card {x // E x}) :
    IsHamiltonianPair p ↔ (returnMap p).IsCycle ∧ (returnMap p).support = Finset.univ := by
  constructor
  · rintro ⟨x0, hx0, hall⟩
    set R := returnMap p
    let z0 : {x // E x} := ⟨x0, hx0⟩
    have horb : ∀ y : {x // E x}, ∃ i : ℕ, (R ^ i) z0 = y := by
      intro y
      obtain ⟨k, hk⟩ := hall y
      obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' k
      · refine ⟨i, Subtype.ext ?_⟩
        rw [← (altWalk_even_odd p z0 i).1, ← hi, hk]
      · exfalso
        have h := (altWalk_even_odd p z0 i).2
        rw [← hi, hk] at h
        exact p.h1.odd_of_even ((R ^ i) z0).2 (h ▸ y.2)
    have hfix : ∀ y : {x // E x}, R y ≠ y := by
      intro y hy
      obtain ⟨i, hi⟩ := horb y
      have h0 : R z0 = z0 := by
        apply (R ^ i).injective
        rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hi, hy]
      have hall' : ∀ w : {x // E x}, w = z0 := by
        intro w
        obtain ⟨j, hj⟩ := horb w
        rw [← hj]
        exact Perm.pow_apply_eq_self_of_apply_eq_self h0 j
      have : Fintype.card {x // E x} ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b => (hall' a).trans (hall' b).symm)
      omega
    refine ⟨⟨z0, hfix z0, fun y _ => ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := horb y
      exact ⟨(i : ℤ), by rw [zpow_natCast]; exact hi⟩
    · exact Finset.eq_univ_iff_forall.mpr fun y => Perm.mem_support.mpr (hfix y)
  · rintro ⟨hc, hs⟩
    have hne : Nonempty {x // E x} := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨z0⟩ := hne
    have hmov : ∀ y : {x // E x}, returnMap p y ≠ y := fun y =>
      Perm.mem_support.mp (hs ▸ Finset.mem_univ y)
    refine ⟨z0, z0.2, fun y => ?_⟩
    by_cases hy : E y
    · obtain ⟨i, hi⟩ := hc.exists_pow_eq (hmov z0) (hmov ⟨y, hy⟩)
      refine ⟨2 * i, ?_⟩
      rw [(altWalk_even_odd p z0 i).1, hi]
    · let w : {x // E x} := ⟨p.M1 y, p.h1.even_of_odd hy⟩
      obtain ⟨i, hi⟩ := hc.exists_pow_eq (hmov z0) (hmov w)
      refine ⟨2 * i + 1, ?_⟩
      rw [(altWalk_even_odd p z0 i).2, hi]
      exact p.h1.invol y

/-- Sign of the return map of a Hamiltonian pair: -(-1)^|E|. -/
theorem hamiltonian_sign (p : MPair E) (hcard : 2 ≤ Fintype.card {x // E x})
    (hH : IsHamiltonianPair p) :
    Perm.sign (returnMap p) = -(-1 : ℤˣ) ^ Fintype.card {x // E x} := by
  obtain ⟨hc, hs⟩ := (hamiltonian_iff_returnMap_cycle p hcard).1 hH
  rw [hc.sign, hs, Finset.card_univ]

omit [DecidableEq α] in
/-- A bipartite perfect matching forces |E| = |α| / 2. -/
theorem two_mul_card_even {M : Perm α} (hM : IsBipMatching E M) :
    2 * Fintype.card {x // E x} = Fintype.card α := by
  have e : {x // E x} ≃ {x // ¬ E x} :=
    { toFun := fun x => ⟨M x, hM.odd_of_even x.2⟩
      invFun := fun y => ⟨M y, hM.even_of_odd y.2⟩
      left_inv := fun x => Subtype.ext (hM.invol x)
      right_inv := fun y => Subtype.ext (hM.invol y) }
  have h1 := Fintype.card_congr e
  have h2 := Fintype.card_subtype_compl E
  have h3 := Fintype.card_subtype_le E
  omega

/-- Sign of a fixed-point-free involution of a finite type: (-1)^(|β| / 2). -/
theorem sign_fixedPointFree_involution {β : Type*} [Fintype β] [DecidableEq β]
    (σ : Perm β) (h2 : σ * σ = 1) (hfp : ∀ x, σ x ≠ x) :
    Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card β / 2) := by
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => Perm.mem_support.mpr (hfp x)
  have hord : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h2)
  have hall : ∀ k ∈ σ.cycleType, k = 2 := by
    intro k hk
    have hdvd : k ∣ 2 := (Perm.dvd_of_mem_cycleType hk).trans hord
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := Perm.two_le_of_mem_cycleType hk
    omega
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate_of_mem hall
  have hsum : σ.cycleType.sum = Fintype.card β := by
    rw [Perm.sum_cycleType, hsupp, Finset.card_univ]
  set c := Multiset.card σ.cycleType with hc
  have hsum2 : σ.cycleType.sum = c * 2 := by
    rw [hrep, Multiset.sum_replicate, smul_eq_mul]
  have hcard : Fintype.card β / 2 = c := by omega
  rw [Perm.sign_of_cycleType, hsum2, hcard, pow_add, pow_mul', neg_one_sq, one_pow, one_mul]

/-! ### Edge counting -/

variable (B : α → α → Prop) [DecidableRel B]

/-- Number of edges of a matching M (indexed by their unique even endpoint) that are
    not base edges in the sense of B. -/
def nonBaseCount (M : Perm α) : ℕ := (Finset.univ.filter fun x => E x ∧ ¬ B x (M x)).card

/-- Non-base edges of the pair. -/
def nonBaseEdges (p : MPair E) : ℕ := nonBaseCount (E := E) B p.M1 + nonBaseCount (E := E) B p.M2

/-- One splice changes M only at its two even endpoints, so it adds at most 2 non-base edges. -/
theorem nonBaseCount_conj_le {M : Perm α} (hM : IsBipMatching E M) (u v : {x // E x}) :
    nonBaseCount (E := E) B (swap (u : α) (v : α) * M * swap (u : α) (v : α)) ≤
      nonBaseCount (E := E) B M + 2 := by
  unfold nonBaseCount
  have hsub : (Finset.univ.filter fun x =>
        E x ∧ ¬ B x ((swap (u : α) (v : α) * M * swap (u : α) (v : α)) x)) ⊆
      (Finset.univ.filter fun x => E x ∧ ¬ B x (M x)) ∪ {(u : α), (v : α)} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hxu : x = (u : α)
    · simp [hxu]
    by_cases hxv : x = (v : α)
    · simp [hxv]
    have hτx : swap (u : α) (v : α) x = x := swap_apply_of_ne_of_ne hxu hxv
    have hval : (swap (u : α) (v : α) * M * swap (u : α) (v : α)) x = M x := by
      rw [Perm.mul_apply, Perm.mul_apply, hτx, swap_even_fix_odd u v (hM.odd_of_even hx.1)]
    rw [hval] at hx
    simp [hx]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ + ({(u : α), (v : α)} : Finset α).card := Finset.card_union_le _ _
    _ ≤ _ := by
      have : ({(u : α), (v : α)} : Finset α).card ≤ 2 := Finset.card_le_two
      omega

theorem nonBaseEdges_splice_le (p : MPair E) (s : SpliceSide × {x // E x} × {x // E x}) :
    nonBaseEdges (E := E) B (splice p s) ≤ nonBaseEdges (E := E) B p + 2 := by
  rcases s with ⟨side, u, v⟩
  cases side with
  | left =>
    have := nonBaseCount_conj_le (E := E) B p.h2 u v
    simp only [nonBaseEdges, splice]
    omega
  | right =>
    have := nonBaseCount_conj_le (E := E) B p.h1 u v
    simp only [nonBaseEdges, splice]
    omega

/-- k splices create at most 2k non-base edges. -/
theorem nonBaseEdges_foldl_le (p : MPair E) (L : List (SpliceSide × {x // E x} × {x // E x})) :
    nonBaseEdges (E := E) B (L.foldl splice p) ≤ nonBaseEdges (E := E) B p + 2 * L.length := by
  induction L generalizing p with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (splice p hd)
    have h2 := nonBaseEdges_splice_le (E := E) B p hd
    omega

end General

/-! ## The hypercube Q_n -/

section Hypercube

/-- Hamming weight of x in its n low bits. -/
def hwt (n x : ℕ) : ℕ := ∑ i ∈ Finset.range n, if x.testBit i then 1 else 0

/-- Even Hamming weight: the bipartition class E_n of Q_n. -/
def evenW (n : ℕ) (x : Fin (2 ^ n)) : Prop := hwt n x.val % 2 = 0

instance (n : ℕ) : DecidablePred (evenW n) := fun x => by unfold evenW; infer_instance

/-- Flipping bit j < n flips the parity of the Hamming weight. -/
theorem hwt_xor_two_pow (n j x : ℕ) (hj : j < n) :
    (hwt n (x ^^^ 2 ^ j) + hwt n x) % 2 = 1 := by
  unfold hwt
  have hj' : j ∈ Finset.range n := Finset.mem_range.mpr hj
  rw [← Finset.add_sum_erase _ _ hj', ← Finset.add_sum_erase _ _ hj']
  have hrest : (∑ i ∈ (Finset.range n).erase j, if (x ^^^ 2 ^ j).testBit i then 1 else 0) =
      ∑ i ∈ (Finset.range n).erase j, if x.testBit i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    simp [Ne.symm hij]
  rw [hrest, Nat.testBit_xor, Nat.testBit_two_pow_self]
  cases x.testBit j <;> simp <;> omega

/-- XOR with a fixed m < 2^n as a permutation of Fin (2^n). -/
def xorPerm (n m : ℕ) (hm : m < 2 ^ n) : Perm (Fin (2 ^ n)) where
  toFun x := ⟨x.val ^^^ m, Nat.xor_lt_two_pow x.isLt hm⟩
  invFun x := ⟨x.val ^^^ m, Nat.xor_lt_two_pow x.isLt hm⟩
  left_inv x := Fin.ext (by simp [Nat.xor_assoc])
  right_inv x := Fin.ext (by simp [Nat.xor_assoc])

theorem xorPerm_val (n m : ℕ) (hm : m < 2 ^ n) (x : Fin (2 ^ n)) :
    (xorPerm n m hm x).val = x.val ^^^ m := rfl

/-- XOR with 2^j (j < n) is a bipartite perfect matching of Q_n (all bit-j edges). -/
theorem xorPerm_bip (n j : ℕ) (hj : j < n) (hm : 2 ^ j < 2 ^ n) :
    IsBipMatching (evenW n) (xorPerm n (2 ^ j) hm) where
  invol x := (xorPerm n (2 ^ j) hm).left_inv x
  flip x := by
    unfold evenW
    rw [xorPerm_val]
    have := hwt_xor_two_pow n j x.val hj
    omega

theorem two_pow_lt_two_pow {j n : ℕ} (h : j < n) : 2 ^ j < 2 ^ n :=
  Nat.pow_lt_pow_right (by norm_num) h

/-- The base pair: M₁⁰(x) = x ⊕ 1 and M₂⁰(x) = x ⊕ 2, i.e. 2^(n-2) parallel copies of
    the C₄ (0 → 1 → 3 → 2) on the Q₂-layers of Q_n. -/
def basePair (n : ℕ) (hn : 2 ≤ n) : MPair (evenW n) where
  M1 := xorPerm n (2 ^ 0) (two_pow_lt_two_pow (by omega))
  M2 := xorPerm n (2 ^ 1) (two_pow_lt_two_pow (by omega))
  h1 := xorPerm_bip n 0 (by omega) _
  h2 := xorPerm_bip n 1 (by omega) _

/-- |E_n| = 2^(n-1). -/
theorem card_evenVertices (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card {x // evenW n x} = 2 ^ (n - 1) := by
  have h := two_mul_card_even (xorPerm_bip n 0 (by omega) (two_pow_lt_two_pow (by omega)))
  rw [Fintype.card_fin] at h
  have : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- The base return map x ↦ x ⊕ 3 on E_n is even for n ≥ 3. -/
theorem sign_returnMap_base (n : ℕ) (hn : 3 ≤ n) :
    Perm.sign (returnMap (basePair n (by omega))) = 1 := by
  set R := returnMap (basePair n (by omega))
  have hval : ∀ x : {x // evenW n x}, ((R x : Fin (2 ^ n)) : ℕ) = x.val.val ^^^ 1 ^^^ 2 := by
    intro x; rfl
  have h2 : R * R = 1 := by
    refine Equiv.ext fun x => Subtype.ext (Fin.ext ?_)
    rw [Perm.mul_apply, hval, hval]
    show x.val.val ^^^ 1 ^^^ 2 ^^^ 1 ^^^ 2 = x.val.val
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases x.val.val.testBit i <;> cases (1 : ℕ).testBit i <;> cases (2 : ℕ).testBit i <;> rfl
  have hfp : ∀ x, R x ≠ x := by
    intro x hx
    have h := congrArg (fun y : {x // evenW n x} => (y.val.val).testBit 0) hx
    simp only [hval, Nat.testBit_xor] at h
    have h1 : (1 : ℕ).testBit 0 = true := by decide
    have h2' : (2 : ℕ).testBit 0 = false := by decide
    rw [h1, h2'] at h
    cases hb : x.val.val.testBit 0 <;> simp [hb] at h
  rw [sign_fixedPointFree_involution R h2 hfp, card_evenVertices n (by omega)]
  have : 2 ^ (n - 1) / 2 = 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  rw [this]
  exact HypercubeGassmann.Stage3.base_sign_Qn n hn

/-- A Hamiltonian pair on Q_n (n ≥ 2) has odd return map. -/
theorem sign_returnMap_hamiltonian_Qn (n : ℕ) (hn : 2 ≤ n) (p : MPair (evenW n))
    (hH : IsHamiltonianPair p) : Perm.sign (returnMap p) = -1 := by
  have hc := card_evenVertices n (by omega)
  have h2 : 2 ≤ Fintype.card {x // evenW n x} := by
    rw [hc]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hamiltonian_sign p h2 hH, hc, (Nat.even_pow.mpr ⟨even_two, by omega⟩).neg_one_pow]

/-- Base edges: directions 1 and 2 (bits 0 and 1). -/
def baseDir (n : ℕ) (x y : Fin (2 ^ n)) : Prop := x.val ^^^ y.val = 1 ∨ x.val ^^^ y.val = 2

instance (n : ℕ) : DecidableRel (baseDir n) := fun x y => by unfold baseDir; infer_instance

/-- Edges of M (by even endpoint) in direction d. -/
def dirCountM (n : ℕ) (M : Perm (Fin (2 ^ n))) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun x => evenW n x ∧ x.val ^^^ (M x).val = d).card

/-- Edges of the pair M₁ ∪ M₂ in direction d. -/
def dirCount (n : ℕ) (p : MPair (evenW n)) (d : ℕ) : ℕ := dirCountM n p.M1 d + dirCountM n p.M2 d

/-- Every edge of M is an edge of Q_n. -/
def IsQnEdgeMatching (n : ℕ) (M : Perm (Fin (2 ^ n))) : Prop :=
  ∀ x : Fin (2 ^ n), ∃ j < n, x.val ^^^ (M x).val = 2 ^ j

/-- M₁ ∪ M₂ is totally balanced on Q_n: all edges are Q_n edges and every coordinate
    direction 2^j (j < n) carries exactly 2^n / n edges. -/
def TotallyBalanced (n : ℕ) (p : MPair (evenW n)) : Prop :=
  IsQnEdgeMatching n p.M1 ∧ IsQnEdgeMatching n p.M2 ∧ ∀ j < n, dirCount n p (2 ^ j) = 2 ^ n / n

theorem nonBaseCount_eq (n : ℕ) (M : Perm (Fin (2 ^ n))) :
    nonBaseCount (E := evenW n) (baseDir n) M + dirCountM n M 1 + dirCountM n M 2 =
      Fintype.card {x // evenW n x} := by
  unfold nonBaseCount dirCountM baseDir
  rw [Fintype.card_subtype]
  set s := Finset.univ.filter (evenW n) with hs
  have e0 : (Finset.univ.filter fun x : Fin (2 ^ n) => evenW n x ∧
      ¬(x.val ^^^ (M x).val = 1 ∨ x.val ^^^ (M x).val = 2)) =
      s.filter (fun x => ¬(x.val ^^^ (M x).val = 1 ∨ x.val ^^^ (M x).val = 2)) := by
    ext x; simp [hs]
  have e1 : (Finset.univ.filter fun x : Fin (2 ^ n) => evenW n x ∧ x.val ^^^ (M x).val = 1) =
      s.filter (fun x => x.val ^^^ (M x).val = 1) := by
    ext x; simp [hs]
  have e2 : (Finset.univ.filter fun x : Fin (2 ^ n) => evenW n x ∧ x.val ^^^ (M x).val = 2) =
      s.filter (fun x => x.val ^^^ (M x).val = 2) := by
    ext x; simp [hs]
  rw [e0, e1, e2]
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := s) (fun x : Fin (2 ^ n) => x.val ^^^ (M x).val = 1 ∨ x.val ^^^ (M x).val = 2)
  have hor : (s.filter fun x : Fin (2 ^ n) =>
      x.val ^^^ (M x).val = 1 ∨ x.val ^^^ (M x).val = 2).card =
      (s.filter fun x => x.val ^^^ (M x).val = 1).card +
        (s.filter fun x => x.val ^^^ (M x).val = 2).card := by
    rw [Finset.filter_or]
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  omega

/-- A totally balanced pair on Q_{2^m} has exactly 2 · kSpec m non-base edges. -/
theorem nonBaseEdges_of_totallyBalanced (m : ℕ) (hm : 2 ≤ m) (p : MPair (evenW (2 ^ m)))
    (hB : TotallyBalanced (2 ^ m) p) :
    nonBaseEdges (E := evenW (2 ^ m)) (baseDir (2 ^ m)) p = 2 * kSpec m := by
  have hlt : m < 2 ^ m := Nat.lt_two_pow_self
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hb0 := hB.2.2 0 (by omega)
  have hb1 := hB.2.2 1 (by omega)
  simp only [pow_zero, pow_one] at hb0 hb1
  have e1 := nonBaseCount_eq (2 ^ m) p.M1
  have e2 := nonBaseCount_eq (2 ^ m) p.M2
  have hc := card_evenVertices (2 ^ m) (by omega)
  have hdiv : 2 ^ (2 ^ m) / 2 ^ m = 2 ^ (2 ^ m - m) := Nat.pow_div hlt.le (by norm_num)
  have hpow : 2 ^ (2 ^ m) = 2 ^ m * 2 ^ (2 ^ m - m) := by
    rw [← pow_add]; congr 1; omega
  have hhalf : 2 * 2 ^ (2 ^ m - 1) = 2 ^ (2 ^ m) := by
    rw [← pow_succ']; congr 1; omega
  have hbud := kSpec_edge_budget m hm
  unfold dirCount at hb0 hb1
  unfold nonBaseEdges
  rw [hdiv] at hb0 hb1
  rw [hbud, Nat.sub_mul]
  have hk : 2 * 2 ^ (2 ^ m - m) ≤ 2 ^ m * 2 ^ (2 ^ m - m) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## End-to-end lower bound -/

/-- **End-to-end universal minimality lower bound**: every sequence of non-degenerate
    elementary face-splices that turns the base pair (x ⊕ 1, x ⊕ 2) on Q_{2^m}, m ≥ 2,
    into a totally balanced Hamiltonian cycle has length at least kSpec m + 1. -/
theorem splice_lower_bound_Qpow (m : ℕ) (hm : 2 ≤ m)
    (L : List (SpliceSide × {x // evenW (2 ^ m) x} × {x // evenW (2 ^ m) x}))
    (hne : ∀ s ∈ L, s.2.1 ≠ s.2.2)
    (hH : IsHamiltonianPair (L.foldl splice (basePair (2 ^ m) (by
      calc 2 ≤ 4 := by norm_num
        _ = 2 ^ 2 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm))))
    (hB : TotallyBalanced (2 ^ m) (L.foldl splice (basePair (2 ^ m) (by
      calc 2 ≤ 4 := by norm_num
        _ = 2 ^ 2 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm)))) :
    kSpec m + 1 ≤ L.length := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  -- edge counting: 2 · kSpec m ≤ 2 · k
  have hcount := nonBaseEdges_foldl_le (E := evenW (2 ^ m)) (baseDir (2 ^ m))
    (basePair (2 ^ m) (by omega)) L
  have hbase : nonBaseEdges (E := evenW (2 ^ m)) (baseDir (2 ^ m))
      (basePair (2 ^ m) (by omega)) = 0 := by
    unfold nonBaseEdges nonBaseCount
    have hA : (Finset.univ.filter fun x => evenW (2 ^ m) x ∧
        ¬ baseDir (2 ^ m) x ((basePair (2 ^ m) (by omega)).M1 x)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hx.2
      left
      show x.val ^^^ (x.val ^^^ 2 ^ 0) = 1
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]; rfl
    have hB' : (Finset.univ.filter fun x => evenW (2 ^ m) x ∧
        ¬ baseDir (2 ^ m) x ((basePair (2 ^ m) (by omega)).M2 x)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hx.2
      right
      show x.val ^^^ (x.val ^^^ 2 ^ 1) = 2
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]; rfl
    rw [hA, hB', Finset.card_empty]
  have hfinal := nonBaseEdges_of_totallyBalanced m hm _ hB
  have hle : kSpec m ≤ L.length := by omega
  -- parity: the final return map is odd, the base one even, so k is odd
  have hsign := sign_returnMap_foldl (basePair (2 ^ m) (by omega)) L hne
  rw [sign_returnMap_hamiltonian_Qn (2 ^ m) (by omega) _ hH,
    sign_returnMap_base (2 ^ m) (by omega), mul_one] at hsign
  have hneq : L.length ≠ kSpec m := by
    intro hlen
    rw [hlen, (kSpec_even m hm).neg_one_pow] at hsign
    exact absurd hsign (by decide)
  omega

/-- **Parity barrier on Q_n (n ≥ 3)**: any splice sequence from the base pair to a
    Hamiltonian cycle has odd length. -/
theorem hamiltonian_splice_count_odd (n : ℕ) (hn : 3 ≤ n)
    (L : List (SpliceSide × {x // evenW n x} × {x // evenW n x}))
    (hne : ∀ s ∈ L, s.2.1 ≠ s.2.2)
    (hH : IsHamiltonianPair (L.foldl splice (basePair n (by omega)))) :
    Odd L.length := by
  have hsign := sign_returnMap_foldl (basePair n (by omega)) L hne
  rw [sign_returnMap_hamiltonian_Qn n (by omega) _ hH, sign_returnMap_base n hn, mul_one] at hsign
  rcases Nat.even_or_odd L.length with h | h
  · rw [h.neg_one_pow] at hsign
    exact absurd hsign (by decide)
  · exact h

/-- 2^n / n is an integer exactly when n is a power of two. -/
theorem dvd_two_pow_self_iff (n : ℕ) : n ∣ 2 ^ n ↔ ∃ m, n = 2 ^ m := by
  rw [Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨i, -, h⟩
    exact ⟨i, h⟩
  · rintro ⟨m, h⟩
    refine ⟨m, ?_, h⟩
    subst h
    exact Nat.lt_two_pow_self.le

/-- Numerical columns of the Q₄, Q₈, Q₁₆ table: |E_n| = 2^(n-1) and 2^n / n. -/
theorem general_table_values :
    2 ^ (4 - 1) = 8 ∧ 2 ^ (8 - 1) = 128 ∧ 2 ^ (16 - 1) = 32768 ∧
    2 ^ 4 / 4 = 4 ∧ 2 ^ 8 / 8 = 32 ∧ 2 ^ 16 / 16 = 4096 := by
  decide

/-! ## Q₄: the minimum is exactly 5 -/

/-- An even vertex of Q₄ = Q_{2^2}. -/
def e4 (k : Fin 16) (h : evenW (2 ^ 2) k) : {x // evenW (2 ^ 2) x} := ⟨k, h⟩

/-- The five face-splices τ₁ = (0 5), τ₂ = (9 12), τ₃ = (6 15) on M₁ and
    τ₄ = (0 10), τ₅ = (12 15) on M₂. -/
def fiveSplicesPair : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}) :=
  [(.right, e4 0 (by decide), e4 5 (by decide)), (.right, e4 9 (by decide), e4 12 (by decide)),
   (.right, e4 6 (by decide), e4 15 (by decide)), (.left, e4 0 (by decide), e4 10 (by decide)),
   (.left, e4 12 (by decide), e4 15 (by decide))]

/-- The pair obtained from the base pair on Q₄ by the five splices. -/
def final4 : MPair (evenW (2 ^ 2)) :=
  fiveSplicesPair.foldl splice (basePair (2 ^ 2) (by norm_num))

/-- The five splices produce exactly the matchings M₁, M₂ of `Stage2BalancedQ4`. -/
theorem final4_eq_stage2 :
    (∀ x : Fin (2 ^ 2 ^ 2), final4.M1 x = HypercubeGassmann.Stage2.M1_final x) ∧
    (∀ x : Fin (2 ^ 2 ^ 2), final4.M2 x = HypercubeGassmann.Stage2.M2_final x) := by
  decide +kernel

theorem final4_hamiltonian : IsHamiltonianPair final4 := by
  have h : ∀ y : Fin (2 ^ 2 ^ 2), ∃ k < 16, altWalk final4 0 k = y := by
    decide +kernel
  refine ⟨0, by decide, fun y => ?_⟩
  obtain ⟨k, -, hk⟩ := h y
  exact ⟨k, hk⟩

theorem final4_totallyBalanced : TotallyBalanced (2 ^ 2) final4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsQnEdgeMatching; decide +kernel
  · unfold IsQnEdgeMatching; decide +kernel
  · decide +kernel

/-- The five splices have the length of the paper's list τ₁, …, τ₅. -/
theorem fiveSplicesPair_length : fiveSplicesPair.length = 5 := rfl

/-- Theorem 4.6, closed form of M₁ = (τ₃ τ₂ τ₁) M₁⁽⁰⁾ (τ₁ τ₂ τ₃) with τ₁ = (0 5), τ₂ = (9 12),
    τ₃ = (6 15). -/
theorem final4_M1_eq :
    final4.M1 = swap (6 : Fin 16) 15 * swap 9 12 * swap 0 5 *
      (basePair (2 ^ 2) (by norm_num)).M1 * (swap 0 5 * swap 9 12 * swap 6 15) := by
  ext x
  revert x
  decide +kernel

/-- Theorem 4.6, closed form of M₂ = (τ₅ τ₄) M₂⁽⁰⁾ (τ₄ τ₅) with τ₄ = (0 10), τ₅ = (12 15). -/
theorem final4_M2_eq :
    final4.M2 = swap (12 : Fin 16) 15 * swap 0 10 *
      (basePair (2 ^ 2) (by norm_num)).M2 * (swap 0 10 * swap 12 15) := by
  ext x
  revert x
  decide +kernel

/-- Theorem 4.6: tracing (M₁, M₂) alternately from 0 gives the paper's 16-cycle. -/
theorem final4_trace :
    (List.range 17).map (fun k => (altWalk final4 0 k).val) =
      [0, 4, 6, 14, 15, 7, 5, 1, 3, 2, 10, 11, 9, 13, 12, 8, 0] := by
  decide +kernel

/-- Theorem 4.6: the return map P|_E reads (0 6 15 5 3 10 9 12). -/
theorem final4_returnMap_cycle :
    [0, 6, 15, 5, 3, 10, 9, 12].map (fun v : Fin 16 => (final4.M2 (final4.M1 v)).val) =
      [6, 15, 5, 3, 10, 9, 12, 0] := by
  decide +kernel

/-- The pair after the first k of the five splices. -/
def pair4 (k : ℕ) : MPair (evenW (2 ^ 2)) :=
  (fiveSplicesPair.take k).foldl splice (basePair (2 ^ 2) (by norm_num))

/-- Table of the five splices: bit spectrum (b₀, b₁, b₂, b₃) of M₁ ∪ M₂ after each step. -/
theorem fiveSplices_spectra :
    (List.range 6).map (fun k => [dirCount (2 ^ 2) (pair4 k) 1, dirCount (2 ^ 2) (pair4 k) 2,
      dirCount (2 ^ 2) (pair4 k) 4, dirCount (2 ^ 2) (pair4 k) 8]) =
    [[8, 8, 0, 0], [6, 8, 2, 0], [4, 8, 4, 0], [2, 8, 4, 2], [2, 6, 4, 4], [4, 4, 4, 4]] := by
  decide +kernel

/-- Table of the five splices: the edges removed and inserted at each step. -/
theorem fiveSplices_edges :
    ((pair4 0).M1 0 = 1 ∧ (pair4 0).M1 5 = 4 ∧ (pair4 1).M1 0 = 4 ∧ (pair4 1).M1 5 = 1) ∧
    ((pair4 1).M1 9 = 8 ∧ (pair4 1).M1 12 = 13 ∧ (pair4 2).M1 9 = 13 ∧ (pair4 2).M1 12 = 8) ∧
    ((pair4 2).M1 6 = 7 ∧ (pair4 2).M1 15 = 14 ∧ (pair4 3).M1 6 = 14 ∧ (pair4 3).M1 15 = 7) ∧
    ((pair4 3).M2 0 = 2 ∧ (pair4 3).M2 10 = 8 ∧ (pair4 4).M2 0 = 8 ∧ (pair4 4).M2 10 = 2) ∧
    ((pair4 4).M2 12 = 14 ∧ (pair4 4).M2 15 = 13 ∧ (pair4 5).M2 12 = 13 ∧
      (pair4 5).M2 15 = 14) := by
  decide +kernel

/-- Table of the five splices: sign of P|_E after k splices is (-1)^k. -/
theorem fiveSplices_signs :
    ∀ k ≤ 5, Perm.sign (returnMap (pair4 k)) = (-1 : ℤˣ) ^ k := by
  intro k hk
  have hne : ∀ s ∈ fiveSplicesPair.take k, s.2.1 ≠ s.2.2 := by
    intro s hs
    have hall : ∀ s ∈ fiveSplicesPair, s.2.1 ≠ s.2.2 := by decide
    exact hall s (List.mem_of_mem_take hs)
  unfold pair4
  rw [sign_returnMap_foldl _ _ hne, sign_returnMap_base (2 ^ 2) (by norm_num), mul_one,
    List.length_take]
  congr 1
  have : fiveSplicesPair.length = 5 := rfl
  omega

/-- **Five is the exact minimum on Q₄**: every splice sequence from four parallel copies
    of C₄ to a totally balanced Hamiltonian cycle of Q₄ has length ≥ 5, and the explicit
    five-splice sequence achieves it. -/
theorem five_is_exact_minimum_Q4 :
    (∀ L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}),
      (∀ s ∈ L, s.2.1 ≠ s.2.2) →
      IsHamiltonianPair (L.foldl splice (basePair (2 ^ 2) (by norm_num))) →
      TotallyBalanced (2 ^ 2) (L.foldl splice (basePair (2 ^ 2) (by norm_num))) →
      5 ≤ L.length) ∧
    (∃ L : List (SpliceSide × {x // evenW (2 ^ 2) x} × {x // evenW (2 ^ 2) x}),
      (∀ s ∈ L, s.2.1 ≠ s.2.2) ∧ L.length = 5 ∧
      IsHamiltonianPair (L.foldl splice (basePair (2 ^ 2) (by norm_num))) ∧
      TotallyBalanced (2 ^ 2) (L.foldl splice (basePair (2 ^ 2) (by norm_num)))) := by
  refine ⟨fun L hne hH hB => ?_, ⟨fiveSplicesPair, by decide, rfl, final4_hamiltonian,
    final4_totallyBalanced⟩⟩
  have h := splice_lower_bound_Qpow 2 le_rfl L hne hH hB
  rw [HypercubeGassmann.Stage3.kSpec_values.1] at h
  exact h

end Hypercube

end HypercubeGassmann.Bridge
