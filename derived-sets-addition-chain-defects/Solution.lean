module

public import Proofs

@[expose] public section
namespace AdditionDefects
open Filter Set Topology

/-- Lemma 2. The limit points of all increasing-chain defects are precisely their translates by one. -/
theorem deletion (star : Bool) :
    derivedSet (increasingDefects star) = (fun x : ℝ => x+1) '' increasingDefects star := by
  rw [increasing_eq_padded]
  exact deletion_result star

/-- Theorem 1 for both ordinary (false) and star (true) chains. -/
theorem closure_identity (star : Bool) :
    closure (defects star) = closure (stableDefects star) ∧
    closure (stableDefects star) = {x | ∃ d ∈ stableDefects star, ∃ k : ℕ, x = d + k} ∧
    derivedSet (defects star) = derivedSet (stableDefects star) ∧
    derivedSet (stableDefects star) = (fun x : ℝ => x+1) '' closure (defects star) := by
  have hd : derivedSet (defects star) = derivedSet (padded star) := by
    rw [← derivedSet_closure (defects star),closure_all]
  have hs : derivedSet (stableDefects star) = derivedSet (padded star) := by
    rw [← derivedSet_closure (stableDefects star),closure_padded]
  exact ⟨(closure_all star).trans (closure_padded star).symm,
    (closure_padded star).trans (padded_stable star),hd.trans hs.symm,
    by rw [hs,closure_all,deletion_result]⟩

/-- Corollary 3. All sufficiently long doublings followed by adding n give stable,
exactly optimal extensions of a shortest chain for a stable positive integer n. -/
theorem stable_extension (star : Bool) (n : ℕ) (hn : 0 < n) (hs : Stable star n) :
    ∀ᶠ k : ℕ in atTop, Stable star (2^k*n+n) ∧
      length star (2^k*n+n) = length star n + k + 1 := by
  exact extension_result hs hn

/-- Both ordinary and star chains have admissible length functions. -/
theorem admissibility (star : Bool) : Admissible (length star) := by
  exact admissible_result star

/-- Theorem 4. Set stable to false for all defects and true for stable defects. -/
theorem initial_segments (L : ℕ → ℕ) (h : Admissible L) (stable : Bool) (k : ℕ) :
    Nonempty (segment L stable k ≃o (Ordinal.omega0.{0}^k).ToType) := by
  exact initial_result L h stable k

/-- Iterated topological form of the translation law in Section 3. -/
theorem iterated_derivative (star : Bool) (k : ℕ) :
    derivedSet^[k] (closure (defects star)) =
      (fun x : ℝ => x+k) '' closure (defects star) := by
  exact iterated_result star k

/-- All intermediate sets between stable defects and the closure, including
the defect set and its closure, have order type ω^ω. -/
theorem global_type (star : Bool) (X : Set ℝ)
    (lo : stableDefects star ⊆ X) (hi : X ⊆ closure (defects star)) :
    Nonempty (X ≃o (Ordinal.omega0.{0}^Ordinal.omega0.{0}).ToType) := by
  rw [closure_all] at hi
  exact set_order star X lo hi

end AdditionDefects
