module

public import Matrices.CoprimeSplitUpper
public import Matrices.DefectEstimate

@[expose] public section


namespace Matrices
open Finset Real

/-- The two-factor estimate in arbitrary positive degrees. -/
theorem splitDegreeCount_upper_pos {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = k+l) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (splitDegreeCount n k l b T : ℝ) ≤ C * T^(n^2-k*l) * log T := by
  have ek : k-1+1 = k := Nat.sub_add_cancel hk
  have el : l-1+1 = l := Nat.sub_add_cancel hl
  simpa only [ek,el,← hn] using splitDegreeCount_upper (k-1) (l-1) b

/-- One constant works for every nontrivial coprime split in a fixed dimension. -/
theorem splitDegreeCount_upper_uniform (n : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ k ∈ Icc 2 (n-2),
      (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T := by
  classical
  suffices ∀ s : Finset ℕ, s ⊆ Icc 2 (n-2) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ k ∈ s,
        (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T from
    this _ (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,le_rfl,by simp⟩
  | @insert k s _ ih =>
    intro hs
    obtain ⟨hk,hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨hkl,hku⟩ := mem_Icc.mp hk
    obtain ⟨c,hc,ec⟩ := splitDegreeCount_upper_pos (n := n) (k := k) (l := n-k)
      (by omega) (by omega) (by omega) b
    obtain ⟨d,hd,ed⟩ := ih hs'
    refine ⟨max c d, hc.le.trans (le_max_left ..), ?_⟩
    intro T ht j hj
    have hl := log_nonneg (show 1 ≤ T by linarith)
    have hz : 0 ≤ T := by linarith
    rcases mem_insert.mp hj with rfl | hj
    · exact (ec ht).trans (by gcongr; exact le_max_left ..)
    · exact (ed ht j hj).trans (by gcongr; exact le_max_right ..)

/-- The entire coprime contribution without linear factors has the quadratic exponent. -/
theorem splitCount_upper (n : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (splitCount n b T : ℝ) ≤ C * T^(n^2-2*(n-2)) * log T := by
  obtain ⟨C,hC,h⟩ := splitDegreeCount_upper_uniform n b
  refine ⟨((Icc 2 (n-2)).card : ℝ) * C, by positivity, ?_⟩
  intro T hT
  have ht : 1 ≤ T := by linarith
  have hp : 0 ≤ T := by linarith
  have hl := log_nonneg ht
  have hs := Nat.cast_le (α := ℝ) |>.mpr (split_le_sum n b T)
  rw [Nat.cast_sum] at hs
  refine hs.trans ?_
  calc
    _ ≤ ∑ _k ∈ Icc 2 (n-2), C * T^(n^2-2*(n-2)) * log T := by
      apply sum_le_sum
      intro k hk
      refine (h hT k hk).trans ?_
      have he := Nat.sub_le_sub_left (split_product_lower hk) (n^2)
      gcongr
    _ = _ := by simp [mul_assoc]

/-- The noncyclic primary contribution has the one-power saving in §4. -/
theorem defectCount_upper (n : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ m : ℕ,
      (defectCount n m b T : ℝ) ≤ C * T^((n+1)^2+3-2*(n+1)) * log T := by
  obtain ⟨C,hC,h⟩ := splitDegreeCount_upper_uniform (n+1) b
  refine ⟨4 * ((Icc 2 (n+1-2)).card : ℝ) * C * 2^((n+1)^2 - 2*(n+1-2)),
    by positivity, ?_⟩
  intro T hT m
  exact defect_estimate n m b hT hC (h (by linarith))

end Matrices
