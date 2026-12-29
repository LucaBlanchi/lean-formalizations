module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.DerivedSet
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.Polynomial.Expand

/-! Addition–multiplication chains without subtraction. -/
@[expose] public section
namespace AMC

/-- Only indices through r are used. The input at index zero costs nothing. -/
def Chain (a : ℕ → ℕ) (r : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i,
    a (i+1) = a j + a k ∨ a (i+1) = a j * a k

def Reaches (n r : ℕ) : Prop := ∃ a : ℕ → ℕ, Chain a r ∧ a r = n

noncomputable def length (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Reaches n r then Nat.find h else 0

noncomputable def defect (n : ℕ) : ℝ :=
  (length n : ℝ) - 1 - Real.logb 2 (Real.logb 2 n)

def Stable (n : ℕ) : Prop := ∀ j : ℕ, length (n^(2^j)) = length n + j

def defects : Set ℝ := {x | ∃ n : ℕ, 1 < n ∧ x = defect n}

/-- Defects of stable integers. Their equality with the minima along squaring orbits
is proved separately. -/
def stableDefects : Set ℝ := {x | ∃ n : ℕ, 1 < n ∧ Stable n ∧ x = defect n}

def padded : Set ℝ := {x | ∃ n : ℕ, 1 < n ∧ ∃ k : ℕ, x = defect n + k}

/-- The doubly exponential scale of Section 1. -/
def tower (t : ℕ) : ℕ := 2^(2^t)

/-- For w = 1 this is P(X). For w = 2 it is the monic reciprocal of F(X)
in Section 5. All positive terms are added before the natural subtraction. -/
def quartic (w x : ℕ) : ℕ := x^4 + 2*x^3 + 2*w*x + w^2 - w*x^2

/-- A straight-line program allowing negative intermediate values. -/
def SignedReaches (n r : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, a 0 = 1 ∧ a r = (n:ℤ) ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i,
    a (i+1) = a j + a k ∨ a (i+1) = a j * a k ∨ a (i+1) = a j - a k

noncomputable def tau (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, SignedReaches n r then Nat.find h else 0

noncomputable def stableLength (n : ℕ) : ℕ :=
  sInf (Set.range (fun j : ℕ => length (n^(2^j)) - j))

noncomputable def gain (n : ℕ) : ℕ := length n - stableLength n


open Filter Set Topology

/-- Stable defects are precisely the minima along repeated squaring orbits. -/
theorem stable_minima :
    (∀ n : ℕ, 1 < n → ∃ j : ℕ, Stable (n^(2^j)) ∧
      ∀ k : ℕ, defect (n^(2^j)) ≤ defect (n^(2^k))) ∧
    stableDefects = {x | ∃ n : ℕ, 1 < n ∧ IsLeast (range (fun k : ℕ => defect (n^(2^k)))) x} := by
  sorry

/-- Section 2, the deletion identity for the defects with nonnegative integral slack. -/
theorem deletion : derivedSet padded = (fun x : ℝ => x+1) '' padded := by
  sorry

/-- Theorem 1.1. The closure is a disjoint union of translates of the stable set. -/
theorem closure_identity :
    closure defects = closure stableDefects ∧
    closure defects = {x | ∃ d ∈ stableDefects, ∃ k : ℕ, x = d + k} ∧
    (∀ d ∈ stableDefects, ∀ e ∈ stableDefects, ∀ j k : ℕ, d+j = e+k → j = k) ∧
    derivedSet (closure defects) = (fun x : ℝ => x+1) '' closure defects := by
  sorry

/-- Section 2. Appending sufficiently many squarings and adding one is optimal
and preserves stability. -/
theorem stable_extension (n : ℕ) (hn : 1 < n) (hs : Stable n) :
    ∀ᶠ k : ℕ in atTop, Stable (n^(2^k)+1) ∧ length (n^(2^k)+1) = length n+k+1 := by
  sorry

/-- Theorem 1.1 for each of the three sets, strictly below a positive integer k. -/
theorem initial_segments (X : Set ℝ)
    (h : X = defects ∨ X = stableDefects ∨ X = closure defects)
    (k : ℕ) (hk : 0 < k) :
    Nonempty ((X ∩ Iio (k:ℝ) : Set ℝ) ≃o (Ordinal.omega0.{0}^k).ToType) := by
  sorry

/-- Theorem 1.1. The three sets are well-ordered of type ω^ω. -/
theorem global_type (X : Set ℝ)
    (h : X = defects ∨ X = stableDefects ∨ X = closure defects) :
    Nonempty (X ≃o (Ordinal.omega0.{0}^Ordinal.omega0.{0}).ToType) := by
  sorry

/-- The minimum defining stable length is attained permanently. -/
theorem stable_length (n : ℕ) (hn : 1 < n) :
    ∀ᶠ j : ℕ in atTop, length (n^(2^j)) = stableLength n + j := by
  sorry

/-- The quartic in the introduction, and the monic reciprocal of the quartic
in Section 5, have divergent overhead and bounded overhead after one squaring. -/
theorem quartic_separation (w : ℕ) (hw : w = 1 ∨ w = 2) :
    (∀ C : ℕ, ∀ᶠ t : ℕ in atTop, t+C < length (quartic w (tower t))) ∧
    (∃ C : ℕ, ∀ t : ℕ, length (quartic w (tower t)^2) ≤ t+C) := by
  sorry

/-- Unbounded savings even for squares with exactly seven binary ones. -/
theorem seven_ones (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, (Nat.digits 2 (quartic 2 (tower t)^2)).sum = 7 ∧
      length (quartic 2 (tower t)^2) + g < length (quartic 2 (tower t)) := by
  sorry

/-- Theorem 1.3, the first assertion. -/
theorem persistent_gains (g : ℕ) :
    ∃ j > g, ∀ N : ℕ, ∃ n > N, 1 < n ∧ gain n = j := by
  sorry

/-- Theorem 1.4, qualitative divergence on the stated family. -/
theorem subtraction_gap (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, tau (tower t - 1) + g < length (tower t - 1) := by
  sorry

open Polynomial

/-- Theorem 1.2, the ordinary length dichotomy. -/
theorem polynomial_dichotomy (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    (∀ᶠ t : ℕ in atTop, 0 < p.eval (tower t : ℤ)) ∧
    ((∀ i, 0 ≤ p.coeff i) → ∃ B : ℕ, ∀ᶠ t : ℕ in atTop,
      length ((p.eval (tower t : ℤ)).toNat) = t+B) ∧
    ((∃ i, p.coeff i < 0) → ∀ B : ℕ, ∀ᶠ t : ℕ in atTop,
      t+B < length ((p.eval (tower t : ℤ)).toNat)) := by
  sorry

/-- Section 5. The first bounded offset in a family can occur at any
specified positive squaring step. -/
theorem first_bounded_offset (J : ℕ) :
    ∃ p : ℤ[X], p.Monic ∧ 0 < p.natDegree ∧
      (∀ j ≤ J, ∀ B : ℕ, ∀ᶠ t : ℕ in atTop,
        t+B < length (((p.eval (tower t : ℤ)).toNat)^(2^j))) ∧
      (∃ B : ℕ, ∀ᶠ t : ℕ in atTop,
        length (((p.eval (tower t : ℤ)).toNat)^(2^(J+1))) = t+B) := by
  sorry

/-- Theorem 1.3. The first stabilizing exponent is unbounded, even
requiring an arbitrarily large saving at the next step. -/
theorem unbounded_horizon (J g N : ℕ) :
    ∃ n > N, 1 < n ∧ length (n^(2^(J+1))) + g < length (n^(2^J)) ∧
      ∀ j ≤ J, stableLength n + j < length (n^(2^j)) := by
  sorry

/-- Theorem 1.2 for each fixed finite horizon, including the first
attainment of its final offset. -/
theorem finite_horizon (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) (J : ℕ)
    (hc : ∀ i, 0 ≤ (p^(2^J)).coeff i) :
    ∃ B j : ℕ, j ≤ J ∧ (∀ i, 0 ≤ (p^(2^j)).coeff i) ∧ ∀ᶠ t : ℕ in atTop,
      let a := (p.eval (tower t : ℤ)).toNat
      length (a^(2^J)) = t+B+J ∧ length (a^(2^j)) = t+B+j ∧
        ∀ k < j, t+B+k < length (a^(2^k)) := by
  sorry

/-- Theorem 1.2. When some dyadic power is coefficientwise nonnegative,
every sufficiently late stabilizing index is at least the first such power index. -/
theorem stabilizing_index (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    (J : ℕ) (hc : ∀ i, 0 ≤ (p^(2^J)).coeff i) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ,
      let a := (p.eval (tower t : ℤ)).toNat
      stableLength a + k = length (a^(2^k)) → ∀ i, 0 ≤ (p^(2^k)).coeff i := by
  sorry

/-- Section 8. Uniform separation below towers even for stable length.
The positive constant here is existential. -/
theorem stable_separation (m C : ℕ) (hm : 1 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t n : ℕ, 1 < n → stableLength n ≤ t+C → n < m^(2^t) →
      Real.logb 2 n / 2^t ≤ Real.logb 2 m - ε := by
  sorry

/-- Theorem 1.2, stable divergence whenever the values lie below the leading term. -/
theorem below_leading (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    (hs : ∀ᶠ t : ℕ in atTop, p.eval (tower t : ℤ) < (tower t : ℤ)^p.natDegree)
    (B : ℕ) : ∀ᶠ t : ℕ in atTop, t+B < stableLength ((p.eval (tower t : ℤ)).toNat) := by
  sorry

/-- The pointwise strict inequality implying G₁(X) < G(X). -/
theorem strict_gain (n : ℕ) (hn : 1 < n) :
    (length n : ℤ) - length (n^2) < gain n := by
  sorry

/-- A pointwise form of the upper bound in Theorem 1.3, even for
the ordinary length in place of the saving. -/
theorem uniform_upper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ X →
      (length n : ℝ) * Real.logb 2 (Real.logb 2 X) ≤ (1+ε) * Real.logb 2 X := by
  sorry

/-- Theorem 1.4, linear simulation for bounded excess over log log. -/
theorem bounded_simulation (D : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 < n → (tau n : ℝ) - Real.logb 2 (Real.logb 2 n) ≤ D →
      length n ≤ 3*tau n+C := by
  sorry

/-- Section 7. A single program may realize the nonzero magnitudes of
any fixed number of selected intermediate registers within the same slope. -/
theorem selected_outputs (D : ℝ) (k : ℕ) :
    ∃ C : ℕ, ∀ (a : ℕ → ℤ) (t : ℕ), a 0 = 1 →
      (∀ i < t, ∃ j ≤ i, ∃ l ≤ i, a (i+1) = a j + a l ∨
        a (i+1) = a j * a l ∨ a (i+1) = a j - a l) →
      1 < (a t).natAbs → (t : ℝ) - Real.logb 2 (Real.logb 2 (a t).natAbs) ≤ D →
      ∀ p : Fin k → ℕ, (∀ j, p j ≤ t) → ∃ s ≤ 3*t+C, ∃ b, Chain b s ∧
        ∀ j, a (p j) = 0 ∨ ∃ l ≤ s, b l = (a (p j)).natAbs := by
  sorry

/-- Section 7. The absolute value of any fixed integer polynomial at
the tower costs at most three operations per squaring plus a constant. -/
theorem polynomial_upper (p : ℤ[X]) :
    ∃ C : ℕ, ∀ t : ℕ, length ((p.eval (tower t : ℤ)).natAbs) ≤ 3*t+C := by
  sorry

/-- Section 7, a single subtraction, with an explicit constant. -/
theorem single_subtraction (U V : ℕ) (h : V < U) (hp : 0 < V) :
    length (U-V) ≤ (length U+1)*(6*Nat.log 2 V+12) := by
  sorry

end AMC
