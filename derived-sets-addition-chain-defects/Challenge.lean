module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.DerivedSet
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.Data.Nat.Digits.Defs

/-! Definitions for ordinary and star addition chains. -/
@[expose] public section
namespace AdditionDefects

/-- Only indices through r are used. The previous term is required in star chains. -/
def Chain (star : Bool) (a : ℕ → ℕ) (r : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i,
    (star = true → j = i) ∧ a (i + 1) = a j + a k

/-- A chain with exactly r additions. -/
def Reaches (star : Bool) (n r : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, Chain star a r ∧ a r = n

noncomputable def length (star : Bool) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Reaches star n r then Nat.find h else 0

noncomputable def defect (star : Bool) (n : ℕ) : ℝ :=
  (length star n : ℝ) - Real.logb 2 n

def Stable (star : Bool) (n : ℕ) : Prop :=
  ∀ k : ℕ, length star (2 ^ k * n) = length star n + k

def defects (star : Bool) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ x = defect star n}

def stableDefects (star : Bool) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ Stable star n ∧ x = defect star n}

/-- Defects with integer slack. This equals the set obtained by allowing nonminimal chains. -/
def padded (star : Bool) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, x = defect star n + k}

/-- Strictly increasing chains of arbitrary length, the manuscript's auxiliary set E. -/
def increasingDefects (star : Bool) : Set ℝ :=
  {x | ∃ (a : ℕ → ℕ) (r : ℕ), Chain star a r ∧
    (∀ i < r, a i < a (i+1)) ∧ x = (r:ℝ) - Real.logb 2 (a r)}



/-- An admissible family's lengths are realized by ordinary chains and satisfy
the doubling bound and the binary bound. The sum of the base-two digits is
the number of ones. -/
def Admissible (L : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → Reaches false n (L n) ∧ L (2*n) ≤ L n + 1 ∧
    L n ≤ Nat.log 2 n + (Nat.digits 2 n).sum - 1

/-- Defects up to k. The flag selects either all defects or just stable ones. -/
def segment (L : ℕ → ℕ) (stable : Bool) (k : ℕ) : Set ℝ :=
  {x | x ∈ Set.Icc (0:ℝ) k ∧ ∃ n : ℕ, 0 < n ∧
    (stable = true → ∀ j : ℕ, L (2^j * n) = L n + j) ∧ x = (L n:ℝ) - Real.logb 2 n}


open Filter Set Topology

/-- Lemma 2. The limit points of all increasing-chain defects are precisely their translates by one. -/
theorem deletion (star : Bool) :
    derivedSet (increasingDefects star) = (fun x : ℝ => x+1) '' increasingDefects star := by
  sorry

/-- Theorem 1 for both ordinary (false) and star (true) chains. -/
theorem closure_identity (star : Bool) :
    closure (defects star) = closure (stableDefects star) ∧
    closure (stableDefects star) = {x | ∃ d ∈ stableDefects star, ∃ k : ℕ, x = d + k} ∧
    derivedSet (defects star) = derivedSet (stableDefects star) ∧
    derivedSet (stableDefects star) = (fun x : ℝ => x+1) '' closure (defects star) := by
  sorry

/-- Corollary 3. All sufficiently long doublings followed by adding n give stable,
exactly optimal extensions of a shortest chain for a stable positive integer n. -/
theorem stable_extension (star : Bool) (n : ℕ) (hn : 0 < n) (hs : Stable star n) :
    ∀ᶠ k : ℕ in atTop, Stable star (2^k*n+n) ∧
      length star (2^k*n+n) = length star n + k + 1 := by
  sorry

/-- Both ordinary and star chains have admissible length functions. -/
theorem admissibility (star : Bool) : Admissible (length star) := by
  sorry

/-- Theorem 4. Set stable to false for all defects and true for stable defects. -/
theorem initial_segments (L : ℕ → ℕ) (h : Admissible L) (stable : Bool) (k : ℕ) :
    Nonempty (segment L stable k ≃o (Ordinal.omega0.{0}^k).ToType) := by
  sorry

/-- Iterated topological form of the translation law in Section 3. -/
theorem iterated_derivative (star : Bool) (k : ℕ) :
    derivedSet^[k] (closure (defects star)) =
      (fun x : ℝ => x+k) '' closure (defects star) := by
  sorry

/-- All intermediate sets between stable defects and the closure, including
the defect set and its closure, have order type ω^ω. -/
theorem global_type (star : Bool) (X : Set ℝ)
    (lo : stableDefects star ⊆ X) (hi : X ⊆ closure (defects star)) :
    Nonempty (X ≃o (Ordinal.omega0.{0}^Ordinal.omega0.{0}).ToType) := by
  sorry

end AdditionDefects
