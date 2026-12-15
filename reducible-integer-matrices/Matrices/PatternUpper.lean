module

public import Matrices.Patterns
public import Matrices.FlagDegrees
public import Matrices.DefectEstimate
public import Mathlib.Order.Filter.Finite

@[expose] public section


namespace Matrices
open Filter Real

def PatternUpper (n : ℕ) (b : Body) : Prop :=
  ∀ {r : ℕ}, 2 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → (∑ i, k i) = n →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (patternCount n k b T false : ℝ) ≤ C * T^(n^2-crossDegree k) * (log T)^(r-1)

theorem PatternUpper.split {n : ℕ} {b : Body} (h : PatternUpper n b)
    {k : ℕ} (hk : k ∈ Finset.Icc 2 (n-2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  have hp : ∀ i, 1 ≤ ![k,n-k] i := by
    intro i
    fin_cases i <;> simp <;> omega
  have hs : (∑ i, ![k,n-k] i) = n := by simp [Fin.sum_univ_two]; omega
  simpa only [patternCount_two, crossDegree_two, show 2-1 = (1:ℕ) by decide, pow_one]
    using h (r := 2) le_rfl _ hp hs

theorem PatternUpper.uniform {n : ℕ} {b : Body} (h : PatternUpper n b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k ∈ Finset.Icc 2 (n-2),
      (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T := by
  suffices ∀ s : Finset ℕ, s ⊆ Finset.Icc 2 (n-2) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k ∈ s,
        (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0, le_rfl, by simp⟩
  | @insert k s _ ih =>
    intro hs
    obtain ⟨hk,hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨c,hc,ec⟩ := h.split hk
    obtain ⟨d,hd,ed⟩ := ih hs'
    refine ⟨max c d, hc.trans (le_max_left ..), ?_⟩
    filter_upwards [ec,ed,eventually_ge_atTop (1:ℝ)] with T ht hu hT j hj
    have hl := log_nonneg hT
    have hz : 0 ≤ T := by linarith
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ht.trans (by gcongr; exact le_max_left ..)
    · exact (hu j hj).trans (by gcongr; exact le_max_right ..)

theorem PatternUpper.defect {n : ℕ} {b : Body} (h : PatternUpper (n+1) b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ m : ℕ,
      (defectCount n m b T : ℝ) ≤ C * T^((n+1)^2+3-2*(n+1)) * log T := by
  obtain ⟨C,hC,e⟩ := h.uniform
  refine ⟨4 * ((Finset.Icc 2 (n+1-2)).card : ℝ) * C * 2^((n+1)^2 - 2*(n+1-2)),
    by positivity, ?_⟩
  obtain ⟨x,hx⟩ := eventually_atTop.1 e
  filter_upwards [eventually_ge_atTop x,eventually_ge_atTop (2:ℝ)] with T hxT ht m
  exact defect_estimate n m b ht hC (hx (2*T) (by linarith))
end Matrices
