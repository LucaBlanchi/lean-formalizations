module

public import Matrices.WeightedCokerLattice

@[expose] public section


namespace Matrices
open MeasureTheory Submodule Metric Module
open scoped ENNReal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lattice_fiber_unnormalized (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hΓ : span ℝ (Γ : Set E) = ⊤)
    {P : Submodule ℝ E} (F : E →ₗ[ℝ] P) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ)
    {u : Set E} (hu : IsAddFundamentalDomain Γ.toAddSubgroup u volume)
    {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in u, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E))) ≤
    ENNReal.ofReal (ZLattice.covolume
      (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))) *
      (if ‖Pᗮ.orthogonalProjectionOnto z‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1) else 0) := by
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := section_discrete Γ P
  have : DiscreteTopology Δ := projection_discrete Γ P (section_full Γ P hΓ F hsur hL)
  have : IsZLattice ℝ Γ := ⟨hΓ⟩
  have : IsZLattice ℝ Δ := ⟨projection_full Γ P hΓ⟩
  have : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  have : Countable Δ.toAddSubgroup := inferInstanceAs (Countable Δ)
  obtain ⟨t,hmt,ht,ht'⟩ := full_cell Δ (projection_full Γ P hΓ) volume
  obtain ⟨v,hmv,hv,hfin⟩ := full_cell Γ hΓ volume
  have hu' : volume u ≠ ⊤ := by
    rw [hu.measure_eq (exactCell_fundamental hv hmv volume)]
    exact hfin
  have h0 := hu.measure_ne_zero (NeZero.ne _)
  have hd : addCovolume Δ.toAddSubgroup Pᗮ volume ≠ ⊤ := by
    rw [(exactCell_fundamental ht hmt volume).covolume_eq_volume volume]
    exact ht'
  have hh := lattice_fiber Γ hΓ F hsur hL hu hz hR
  have he : ENNReal.ofReal (ZLattice.covolume Δ) = addCovolume Δ.toAddSubgroup Pᗮ volume := ENNReal.ofReal_toReal hd
  rw [he]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ (volume u)⁻¹] at hh
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.mpr hu')
    (ENNReal.inv_ne_top.mpr h0)).mp hh

theorem lattice_fiber_sum (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hΓ : span ℝ (Γ : Set E) = ⊤)
    {P : Submodule ℝ E} (F : E →ₗ[ℝ] P) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ)
    {u : Set E} (hu : IsAddFundamentalDomain Γ.toAddSubgroup u volume)
    {R : ℝ} (hR : 0 ≤ R) (A : Set Γ) {M : ℝ}
    (hc : ∀ z ∈ A, ‖Pᗮ.orthogonalProjectionOnto z.val‖ ≤ R →
      ∀ s : Finset Pᗮ, (∀ y ∈ s, y ∈ Γ.map
        (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) ∧ ‖y‖ ≤ R) →
        ZLattice.covolume (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) *
          (s.card : ℝ) ≤ M) :
    (∫⁻ x in u, ∑' a : Γ, A.indicator (fun a =>
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val + (F x : E))) a) ≤
    ENNReal.ofReal M * (ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1)) := by
  classical
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := section_discrete Γ P
  have : DiscreteTopology Δ := projection_discrete Γ P (section_full Γ P hΓ F hsur hL)
  have : IsZLattice ℝ Γ := ⟨hΓ⟩
  have : IsZLattice ℝ Δ := ⟨projection_full Γ P hΓ⟩
  let p : Γ → Δ := fun z => ⟨Pᗮ.orthogonalProjectionOnto z.val, z.val,z.property,rfl⟩
  let g (a : Γ) (x : E) := A.indicator (fun a =>
    (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val + (F x : E))) a
  let I (a : Γ) := ∫⁻ x in u, g a x
  have hm (a : Γ) : Measurable (g a) := by
    by_cases ha : a ∈ A
    · simp only [g, Set.indicator_of_mem ha]
      exact (measurable_const.indicator measurableSet_closedBall).comp
        (measurable_const.add (continuous_subtype_val.comp F.continuous_of_finiteDimensional).measurable)
    · simp only [g, Set.indicator_of_notMem ha]
      exact measurable_const
  let D := ENNReal.ofReal (ZLattice.covolume Δ)
  let V := ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1)
  let good (y : Δ) := (∃ z ∈ A, p z = y) ∧ ‖y.val‖ ≤ R
  have hper (y : Δ) :
      (∑' a : p ⁻¹' {y}, I a.val) ≤ if good y then D * V else 0 := by
    by_cases ha : ∃ z ∈ A, p z = y
    · obtain ⟨z,hz,rfl⟩ := ha
      have he : ∀ a : Γ, a ∈ p ⁻¹' {p z} ↔ a.val - z.val ∈ P := by
        intro a
        change p a = p z ↔ _
        rw [Subtype.ext_iff]
        change Pᗮ.orthogonalProjectionOnto a.val = Pᗮ.orthogonalProjectionOnto z.val ↔ _
        rw [← sub_eq_zero, ← map_sub, orthogonalProjectionOnto_eq_zero_iff, orthogonal_orthogonal]
      let e : (p ⁻¹' {p z}) ≃ {a : Γ // a.val - z.val ∈ P} := Equiv.subtypeEquivRight he
      rw [← e.symm.tsum_eq, ← lintegral_tsum (f := fun a => g (e.symm a).val)
        (fun a => (hm _).aemeasurable)]
      have hb := lattice_fiber_unnormalized Γ hΓ F hsur hL hu z.property hR
      refine le_trans ?_ (hb.trans ?_)
      · apply lintegral_mono
        intro x
        apply ENNReal.tsum_le_tsum
        intro a
        exact Set.indicator_le_self _ _ _
      · have hx : ∃ b ∈ A, p b = p z := ⟨z,hz,rfl⟩
        simp only [good, hx, true_and, D, V, p]
        split <;> simp [Δ]
    · have hnot (a : p ⁻¹' {y}) : a.val ∉ A := fun h => ha ⟨_,h,a.property⟩
      simp only [I,g,Set.indicator_of_notMem (hnot _),lintegral_zero,tsum_zero]
      exact bot_le
  rw [lintegral_tsum (f := g) (fun a => (hm a).aemeasurable), ← ENNReal.tsum_fiberwise I p]
  refine (ENNReal.tsum_le_tsum hper).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro t
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ D]
  apply mul_le_mul_of_nonneg_right _ bot_le
  let s := t.filter good
  by_cases hn : s.Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨⟨z,hz,he⟩,hr⟩ := (Finset.mem_filter.mp hy).2
    have hh := hc z hz (by change ‖(p z).val‖ ≤ R; rwa [he]) (s.image Subtype.val) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a.property,(Finset.mem_filter.mp ha).2.2⟩)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (ZLattice.covolume_pos Δ volume).le, ENNReal.ofReal_natCast] at hh'
    exact hh'
  · change D * (s.card : ℝ≥0∞) ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end
end Matrices
