module

public import Proofs.ShiftAverages

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset MeasureTheory
noncomputable section

variable {D : Data} {μ : Measure (space D)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (advance D 1) μ μ)
    {y : ℕ → ℝ} (hy : ∀ i, ∫ x, column D i x ∂μ = y i)

theorem integrable {f : space D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrated_bound {f : space D → ℝ} (hf : Continuous f) {c : ℝ} (hb : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono (integrable hf.abs) (integrable_const c) hb).trans (by simp)

theorem primary_cont (t : ℤ) (i : ℕ) :
    Continuous (fun x : space D => (primary x.val t i:ℝ)) :=
  cast_cont ((continuous_primary t i).comp (continuous_subtype_val (p:=fun x => x ∈ space D)))

theorem row_cont (v : Rows) (j : ℕ) (t : ℤ) :
    Continuous (fun x : space D => (dot v j (primary x.val t):ℝ)) :=
  cast_cont ((continuous_dot v j t).comp (continuous_subtype_val (p:=fun x => x ∈ space D)))

omit [IsProbabilityMeasure μ] in
include hμ in
theorem integral_step {f : space D → ℝ} (hf : Continuous f) :
    ∫ x, f (advance D 1 x) ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_map hμ.measurable.aemeasurable hf.aestronglyMeasurable,hμ.map_eq]

omit [IsProbabilityMeasure μ] in
include hμ hy in
theorem primary_integral (i : ℕ) (t : ℤ) (ht : 0 ≤ t) :
    ∫ x, (primary x.val t i:ℝ) ∂μ = y i := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le ht
  induction k with
  | zero => exact hy i
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (integral_step hμ (primary_cont (D:=D) k i)).trans (ih (by omega))

include hμ hy in
theorem row_integral (v : Rows) (j : ℕ) (t : ℤ) (ht : 0 ≤ t) :
    ∫ x, (dot v j (primary x.val t):ℝ) ∂μ = eval v j y := by
  unfold dot eval
  simp only [Int.cast_sum,Int.cast_mul]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable (primary_cont t i)).const_mul ((v j i):ℝ))]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,primary_integral hμ hy i t ht]

include hμ hy in
theorem integral_relation (j : ℕ) : eval D.r j y = 0 := by
  have he (x : space D) : (dot D.r j (primary x.val 0):ℝ) =
      auxiliary D j (advance D 1 x) - auxiliary D j x := by
    rw [← (x.property.1 0 j).2.2,Int.cast_sub]
    rfl
  rw [← row_integral hμ hy _ _ 0 le_rfl]
  simp only [he]
  have hc := auxiliary_continuous D j
  have hh : Continuous (fun x => auxiliary D j (advance D 1 x)) := hc.comp (advance_continuous D 1)
  rw [integral_sub (integrable hh) (integrable hc),
    integral_step hμ hc,sub_self]

include hμ hy in
theorem block_integral (v : Rows) (j : ℕ) (n : ℕ) :
    ∫ x, ((∑ t ∈ Ico (0:ℤ) n, dot v j (primary x.val t) : ℤ) : ℝ) ∂μ = (n:ℝ)*eval v j y := by
  simp only [Int.cast_sum]
  rw [integral_finsetSum _ (fun t _ => integrable (row_cont v j t))]
  rw [sum_congr rfl (fun t ht => row_integral hμ hy v j t (mem_Ico.mp ht).1),
    sum_const,nsmul_eq_mul,Int.card_Ico]
  simp

end
end ZeroSeminorm.Encoding
