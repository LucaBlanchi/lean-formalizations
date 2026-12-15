module

public import Matrices.BinaryCovolume

@[expose] public section


namespace Matrices
open Real Submodule
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {r : ℝ}

theorem binaryArea_smul (r : ℝ) (u v : E) :
    binaryArea (r • u) (r • v) = r^2 * binaryArea u v := by
  simpa [← sq,abs_of_nonneg (sq_nonneg r)] using binaryArea_change u v r 0 0 r

private theorem BinaryReduced.mk_iff : BinaryReduced u v ↔ u ≠ 0 ∧ 2 * |inner ℝ u v| ≤ ‖u‖^2 ∧ ‖u‖ ≤ ‖v‖ :=
  ⟨fun h => ⟨h.nz,h.strip,h.length⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
private theorem BinaryStrict.mk_iff : BinaryStrict u v ↔ u ≠ 0 ∧ 2 * |inner ℝ u v| < ‖u‖^2 ∧ ‖u‖ < ‖v‖ :=
  ⟨fun h => ⟨h.nz,h.strip,h.length⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem binaryReduced_smul_iff (hr : 0 < r) :
    BinaryReduced (r • u) (r • v) ↔ BinaryReduced u v := by
  have hs : 2 * |inner ℝ (r • u) (r • v)| = r^2 * (2 * |inner ℝ u v|) := by
    rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, abs_of_pos hr]
    ring
  simp only [BinaryReduced.mk_iff,hs,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,
    mul_le_mul_iff_right₀ (sq_pos_of_pos hr),mul_le_mul_iff_right₀ hr,
    ne_eq,smul_eq_zero,hr.ne',false_or]

theorem binaryStrict_smul_iff (hr : 0 < r) :
    BinaryStrict (r • u) (r • v) ↔ BinaryStrict u v := by
  have hs : 2 * |inner ℝ (r • u) (r • v)| = r^2 * (2 * |inner ℝ u v|) := by
    rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, abs_of_pos hr]
    ring
  simp only [BinaryStrict.mk_iff,hs,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,
    mul_lt_mul_iff_right₀ (sq_pos_of_pos hr),mul_lt_mul_iff_right₀ hr,
    ne_eq,smul_eq_zero,hr.ne',false_or]

theorem binary_span_smul (hr : 0 < r) :
    span ℝ ({r • u,r • v} : Set E) = span ℝ {u,v} := by
  apply le_antisymm
  · rw [span_le]
    rintro _ (rfl|h)
    · exact smul_mem _ _ (subset_span (by simp))
    · rw [Set.mem_singleton_iff] at h
      rw [h]; exact smul_mem _ _ (subset_span (by simp))
  · rw [span_le]
    intro x hx
    have hh : r • x ∈ span ℝ ({r • u,r • v} : Set E) := by
      apply subset_span
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl|rfl <;> simp
    simpa [hr.ne'] using smul_mem _ r⁻¹ hh

end
end Matrices
