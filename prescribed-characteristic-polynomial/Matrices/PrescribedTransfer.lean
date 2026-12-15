module

public import Matrices.PrescribedCentral

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι κ H K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace H] [MeasurableSpace K]

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrix_reindex_volume (e : ι ≃ κ) :
    MeasurePreserving (fun A : Matrix ι ι ℝ => A.submatrix e.symm e.symm)
      (matrixVolume ι ι) (matrixVolume κ κ) := by
  have he := volume_measurePreserving_piCongrLeft (fun _ : κ => ι → ℝ) e
  have hh := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e
  have hm : MeasurePreserving (fun A : κ → ι → ℝ => fun i =>
      (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e) (A i)) :=
    volume_preserving_pi (α' := fun _ => ι → ℝ) (β' := fun _ => κ → ℝ) (fun _ => hh)
  change MeasurePreserving (fun A : ι → ι → ℝ => fun i j => A (e.symm i) (e.symm j))
  convert hm.comp he using 1
  funext A i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp [MeasurableEquiv.coe_piCongrLeft]

theorem realHaar_reindex (e : ι ≃ κ) :
    MeasurePreserving (fun A : Matrix ι ι ℝ => A.submatrix e.symm e.symm)
      (realHaar ι) (realHaar κ) := by
  have hm := matrix_reindex_volume e
  refine ⟨hm.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm.measurable hs,realHaar,realHaar,
    withDensity_apply _ hs,withDensity_apply _ (hm.measurable hs),
    ← lintegral_indicator hs,← lintegral_indicator (hm.measurable hs),
    ← hm.map_eq,lintegral_map (measurable_realWeight.indicator hs) hm.measurable]
  apply lintegral_congr
  intro G
  by_cases h : G.submatrix e.symm e.symm ∈ s
  · simp [Set.mem_preimage,h,realWeight,Fintype.card_congr e,det_submatrix_equiv_self]
  simp [Set.mem_preimage,h]

theorem orb_reindex (A G : Matrix ι ι ℝ) (hg : G.det ≠ 0) (e : ι ≃ κ) :
    frob (orb (A.submatrix e.symm e.symm) (G.submatrix e.symm e.symm)) =
    frob (orb A G) := by
  have hi : (G.submatrix e.symm e.symm)⁻¹ = G⁻¹.submatrix e.symm e.symm := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)]
    simp
  rw [orb,orb,hi,← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
    ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, frob_submatrix_equiv]


theorem Central.bound_transfer {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    {L : Central A H} {R : Central B K} {μ : Measure H} {ν : Measure K}
    {T : ℝ} {C : ℝ≥0∞}
    (hl : L.bound μ T C) (P : GL ι ℝ) (e : ι ≃ κ)
    (hp : A*P.val = P.val * B.submatrix e e) {j : K → H} (hj : MeasurePreserving j ν μ)
    (he : ∀ k,L.act (j k)*P.val = P.val*(R.act k).submatrix e e) :
    R.bound ν T C := by
  let f (G : Matrix ι ι ℝ) := (G*P.val).submatrix e.symm e.symm
  have hn := isUnit_iff_ne_zero.mp (P.val.isUnit_iff_isUnit_det.mp P.isUnit)
  have hm : MeasurePreserving f (realHaar ι) (realHaar κ) := by
    have hh := realHaar_transport (show (1 : Matrix ι ι ℝ).det ≠ 0 by simp) hn
    simp only [Matrix.one_mul] at hh
    exact (realHaar_reindex e).comp hh
  have hd (G) : (f G).det ≠ 0 ↔ G.det ≠ 0 := by
    simp [f,det_submatrix_equiv_self,det_mul,hn]
  intro F hf hz c hc
  rw [← hm.lintegral_comp hf]
  apply hl _ (hf.comp hm.measurable)
  · intro G hG
    obtain ⟨hg,ht⟩ := hz (f G) hG
    have gg := (hd G).mp hg
    refine ⟨gg,?_⟩
    have ho := orb_reindex (B.submatrix e e) (G*P.val)
      (by rw [det_mul];exact mul_ne_zero gg hn) e
    have hi : (G*P.val)⁻¹ = (P⁻¹).val * G⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.mul_assoc,← Matrix.mul_assoc P.val,Units.mul_inv,Matrix.one_mul,
        Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr gg)]
    have heq : orb (B.submatrix e e) (G*P.val) = orb A G := by
      rw [orb,orb,hi,Matrix.mul_assoc G P.val,← hp,← Matrix.mul_assoc G A,
        Matrix.mul_assoc _ P.val,← Matrix.mul_assoc P.val,Units.mul_inv,Matrix.one_mul]
    rw [heq] at ho
    simp only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] at ho
    exact ho.ge.trans ht
  intro G hG
  have hf' : Measurable (fun h => F (f (G*L.act h))) :=
    hf.comp (hm.measurable.comp (measurable_rect_mul measurable_const L.meas))
  erw [← hj.lintegral_comp hf']
  refine le_trans (le_of_eq ?_) (hc (f G) ((hd G).mpr hG))
  apply lintegral_congr
  intro k
  have hx : f (G * L.act (j k)) = f G * R.act k := by
    unfold f
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,
      Matrix.submatrix_mul _ _ _ e.symm _ e.symm.bijective]
    simp [Matrix.submatrix_submatrix]
  exact congrArg F hx
end
end Matrices.Prescribed
