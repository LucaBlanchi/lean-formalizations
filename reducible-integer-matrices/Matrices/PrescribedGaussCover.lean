module

public import Matrices.PrescribedGaussHaar
public import Matrices.PrescribedPivot

@[expose] public section
namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem realHaar_permute (e : Equiv.Perm ι) :
    MeasurePreserving (fun G : Matrix ι ι ℝ => G.submatrix e id) (realHaar ι) (realHaar ι) := by
  have hm := permute_rows_volume (κ := ι) e
  refine weighted_preserving hm.measurable measurable_realWeight one_ne_zero ENNReal.one_ne_top
    (by rw [one_smul];exact hm.map_eq) ?_
  intro G
  rw [realWeight,realWeight,one_mul,
    show |(G.submatrix e id).det| = |G.det| from abs_det_submatrix_equiv_equiv e (Equiv.refl _) G]

def pivotSet (ι κ : Type) [Fintype ι] [DecidableEq ι] :=
  {G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ | G.toBlocks₁₁.det ≠ 0 ∧
    ∀ j i, |(G.toBlocks₂₁*G.toBlocks₁₁⁻¹) j i| ≤ 1}

omit [DecidableEq κ] in
theorem measurable_pivotSet : MeasurableSet (pivotSet ι κ) := by
  have hp : Measurable (fun G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ => G.toBlocks₁₁) :=
    Measurable.of_eval_matrix _ fun _ _ => Matrix.measurable_apply
  have hc : Measurable (fun G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ => G.toBlocks₂₁) :=
    Measurable.of_eval_matrix _ fun _ _ => Matrix.measurable_apply
  have hm := measurable_rect_mul hc (measurable_matrix_inverse.comp hp)
  refine MeasurableSet.inter (measurableSet_eq_fun ((meas_det _).comp hp) measurable_const).compl ?_
  change MeasurableSet {G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ | ∀ j i, |(G.toBlocks₂₁*G.toBlocks₁₁⁻¹) j i| ≤ 1}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp hm.eval_matrix) measurable_const

def smallTwist (κ ι : Type) := {Z : Matrix κ ι ℝ | ∀ j i, |Z j i| ≤ 1}

omit [DecidableEq ι] [DecidableEq κ] in
theorem smallTwist_volume : matrixVolume κ ι (smallTwist κ ι) =
    (2:ℝ≥0∞)^(Fintype.card κ * Fintype.card ι) := by
  simpa [smallTwist,Set.mem_Icc,abs_le,Real.volume_Icc,show (1:ℝ)- -1=2 by norm_num,
    pow_mul,Nat.mul_comm] using matrixVolume_box κ ι (fun _ _ => Set.Icc (-1:ℝ) 1)

theorem one_gauss_chart {F : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → ℝ≥0∞}
    (hf : Measurable F) (hz : ∀ G, F G ≠ 0 → G.det ≠ 0)
    {C : ℝ≥0∞} (hb : ∀ Z ∈ smallTwist κ ι,
      (∫⁻ P, ∫⁻ Q,∫⁻ U,F (gauss P Z (U*Q) Q)
        ∂matrixVolume ι κ ∂realHaar κ ∂realHaar ι) ≤ C) :
    (∫⁻ G, (pivotSet ι κ).indicator F G ∂realHaar (ι ⊕ κ)) ≤
      C * (2:ℝ≥0∞)^(Fintype.card κ * Fintype.card ι) := by
  have hs : MeasurableSet (smallTwist κ ι) := by
    simp only [smallTwist,Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp Matrix.measurable_apply) measurable_const
  have hn : ∀ G,(pivotSet ι κ).indicator F G ≠ 0 → G.toBlocks₁₁.det ≠ 0 ∧ G.det ≠ 0 := by
    intro G h
    have hg := Set.mem_of_indicator_ne_zero h
    rw [Set.indicator_of_mem hg] at h
    exact ⟨hg.1,hz G h⟩
  rw [realHaar_gauss (hf.indicator measurable_pivotSet) hn,← smallTwist_volume,
    ← lintegral_indicator_const hs]
  apply lintegral_mono
  intro Z
  by_cases hm : Z ∈ smallTwist κ ι
  · rw [Set.indicator_of_mem hm]
    exact (lintegral_mono fun _ => lintegral_mono fun _ =>
      lintegral_mono fun _ => Set.indicator_le_self _ _ _).trans (hb Z hm)
  have he (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ) (U : Matrix ι κ ℝ) :
      gauss P Z (U*Q) Q ∉ pivotSet ι κ := by
    intro h
    have hp : P.det ≠ 0 := h.1
    have hh : ∀ j i, |(Z*P*P⁻¹) j i| ≤ 1 := h.2
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hp),Matrix.mul_one] at hh
    exact hm hh
  simp [Set.indicator_of_notMem,he]


theorem realHaar_blocks {F : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → ℝ≥0∞}
    (hf : Measurable F) (hz : ∀ G, F G ≠ 0 → G.det ≠ 0)
    {C : ℝ≥0∞} (hb : ∀ (e : Equiv.Perm (ι ⊕ κ)) (Z : Matrix κ ι ℝ), Z ∈ smallTwist κ ι →
      (∫⁻ P, ∫⁻ Q,∫⁻ U,F ((gauss P Z (U*Q) Q).submatrix e id)
        ∂matrixVolume ι κ ∂realHaar κ ∂realHaar ι) ≤ C) :
    (∫⁻ G,F G ∂realHaar (ι ⊕ κ)) ≤
      ((Fintype.card (ι ⊕ κ)).factorial : ℝ≥0∞) *
        (C * (2:ℝ≥0∞)^(Fintype.card κ * Fintype.card ι)) := by
  let G (e : Equiv.Perm (ι ⊕ κ)) (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :=
    F (A.submatrix e.symm id)
  have hg (e) : Measurable (G e) := hf.comp (realHaar_permute e.symm).measurable
  let S (e : Equiv.Perm (ι ⊕ κ)) (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :=
    (pivotSet ι κ).indicator (G e) (A.submatrix e id)
  have hs (e) : Measurable (S e) :=
    ((hg e).indicator measurable_pivotSet).comp (realHaar_permute e).measurable
  have he (A) : F A ≤ ∑ e, S e A := by
    by_cases h : F A = 0
    · simp [h]
    obtain ⟨e,hm⟩ := real_pivot A (hz A h)
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => S e A) (fun _ _ => zero_le)
      (Finset.mem_univ e))
    have hm' : A.submatrix e id ∈ pivotSet ι κ := hm
    unfold S
    rw [Set.indicator_of_mem hm']
    simp [G,Matrix.submatrix_submatrix]
  refine (lintegral_mono he).trans ?_
  rw [lintegral_finsetSum _ (fun e _ => hs e)]
  have ha (e) : (∫⁻ A,S e A ∂realHaar (ι ⊕ κ)) ≤
      C * (2:ℝ≥0∞)^(Fintype.card κ * Fintype.card ι) := by
    have hu := (realHaar_permute e).lintegral_comp ((hg e).indicator measurable_pivotSet)
    refine le_trans hu.le (one_gauss_chart (hg e) ?_ (hb e.symm))
    intro A hn
    apply abs_ne_zero.mp
    rw [← abs_det_submatrix_equiv_equiv e.symm (Equiv.refl _) A]
    exact abs_ne_zero.mpr (hz _ hn)
  refine (Finset.sum_le_sum (fun e _ => ha e)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_perm]

end
end Matrices.Prescribed
