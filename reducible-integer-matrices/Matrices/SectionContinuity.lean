module

public import Matrices.SectionVolume
public import Matrices.BinaryBoundary
public import Matrices.RiemannCell

@[expose] public section


namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped Topology
noncomputable section

variable {n : ℕ}

theorem section_entry_boundary (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ∀ᵐ z ∂volume, |sectionMatrix l Q z i j| ≠ 1 := by
  let f := fun z => sectionMatrix l Q z i j
  by_cases h : ∃ w, f w ≠ 0
  · obtain ⟨w,hw⟩ := h
    have hc : Continuous f := by
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (sectionMatrix l Q).continuous_of_finiteDimensional)
    have hh (c : ℝ) : ∀ᵐ z ∂volume, f z ≠ c := by
      apply ae_ne_of_shift w f hc
      intro z
      apply Set.Subsingleton.finite
      intro a ha b hb
      have he : f (z+a • w) = f (z+b • w) := (show _ = c from ha).trans (Eq.symm hb)
      simp only [f,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at he
      exact mul_right_cancel₀ hw (add_left_cancel he)
    filter_upwards [hh 1, hh (-1)] with z hz hz'
    change |f z| ≠ 1
    rcases le_total 0 (f z) with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact fun he => hz' (by linarith)
  · push Not at h
    exact Eventually.of_forall fun z => by change |f z| ≠ 1; simp [h]

theorem sectionVolume_tendsto {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    (l : Fin n → Fin 2) (b : Body)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Qᵀ*Q = 1)
    {P : α → Matrix (Fin n) (Fin n) ℝ} (hp : ∀ᶠ i in L, (P i)ᵀ * P i = 1)
    (ht : Tendsto P L (𝓝 Q)) :
    Tendsto (fun i => sectionVolume l b (sectionSpan l (P i))) L
      (𝓝 (sectionVolume l b (sectionSpan l Q))) := by
  cases b with
  | ball =>
    apply tendsto_const_nhds.congr'
    filter_upwards [hp] with i hi
    rw [sectionVolume_eq _ _ hq,sectionVolume_eq _ _ hi,
      orthogonalSection_ball _ hq,orthogonalSection_ball _ hi]
  | box =>
    let F := fun R : Matrix (Fin n) (Fin n) ℝ =>
      (orthogonalSection l R .box 1).indicator (fun _ => (1:ℝ))
    have he (R : Matrix (Fin n) (Fin n) ℝ) (hr : Rᵀ * R = 1) :
        sectionVolume l .box (sectionSpan l R) = ∫ z, F R z := by
      rw [sectionVolume_eq _ _ hr]
      unfold F
      rw [integral_indicator (orthogonalSection_measurable _ _ _ _),setIntegral_const,smul_eq_mul,mul_one]
    rw [he Q hq]
    let S := closedBall (0 : SectionSpace l) ((n+1:ℝ)*1)
    refine Tendsto.congr' (hp.mono fun i hi => (he _ hi).symm)
      (tendsto_integral_filter_of_dominated_convergence (F := fun i => F (P i))
        (S.indicator (fun _ => (1:ℝ))) ?_ ?_ ?_ ?_)
    · exact Eventually.of_forall fun i =>
        (measurable_const.indicator (orthogonalSection_measurable _ _ _ _)).aestronglyMeasurable
    · filter_upwards [hp] with i hi
      apply Eventually.of_forall
      intro z
      by_cases hz : z ∈ orthogonalSection l (P i) .box 1
      · have hzs : z ∈ S := orthogonalSection_subset_ball l hi .box zero_le_one hz
        simp [F,hz,hzs]
      · rw [show F (P i) z = 0 from Set.indicator_of_notMem hz _,norm_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · exact (integrableOn_const (isBounded_closedBall.measure_lt_top.ne)).integrable_indicator measurableSet_closedBall
    · have ha : ∀ᵐ z ∂volume, ∀ i j, |sectionMatrix l Q z i j| ≠ 1 :=
        ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => section_entry_boundary l Q i j
      filter_upwards [ha] with z hz
      have hh (i j) : ∀ᶠ k in L, |sectionMatrix l (P k) z i j| ≤ 1 ↔ |sectionMatrix l Q z i j| ≤ 1 := by
        have hm : Continuous (fun R : Matrix (Fin n) (Fin n) ℝ => |sectionMatrix l R z i j|) := by
          change Continuous (fun R : Matrix (Fin n) (Fin n) ℝ => |(R * entryMat l (fun a => z a) * Rᵀ) i j|)
          fun_prop
        have hv := (hm.tendsto Q).comp ht
        rcases lt_or_gt_of_ne (hz i j) with h|h
        · exact (hv.eventually (gt_mem_nhds h)).mono fun _ hk => iff_of_true hk.le h.le
        · exact (hv.eventually (lt_mem_nhds h)).mono fun _ hk => iff_of_false hk.not_ge h.not_ge
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hh i))] with k hk
      simp only [F,Set.indicator,orthogonalSection,Set.mem_preimage,matrixBody,Set.mem_ofPred_eq,hk]

end
end Matrices
