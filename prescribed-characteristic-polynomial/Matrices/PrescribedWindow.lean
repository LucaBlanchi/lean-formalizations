module

public import Matrices.PrescribedParabolic
public import Matrices.PrescribedGaussOrb

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def window (d : ℝ) : Set (Matrix ι ι ℝ) :=
  {G | frob G ≤ d ∧ frob G⁻¹ ≤ d}

def windowTest (d : ℝ) (G : Matrix ι ι ℝ) : ℝ≥0∞ :=
  (window d).indicator (fun _ => 1) G

theorem measurable_window (d : ℝ) : MeasurableSet (window (ι:=ι) d) :=
  (measurable_frob_ball ι ι d).inter ((measurable_frob_ball ι ι d).preimage measurable_matrix_inverse)

theorem measurable_windowTest (d : ℝ) : Measurable (windowTest (ι:=ι) d) :=
  measurable_const.indicator (measurable_window d)

theorem window_orth (d : ℝ) (G Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    windowTest d (Q * G) = windowTest d G := by
  have he : Q * G ∈ window d ↔ G ∈ window d := by
    simp only [window,mem_ofPred_eq,frob_orthogonal_left G hQ,
    Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hQ,frob_orthogonal_right _ hQ]
  unfold windowTest
  by_cases h : G ∈ window d
  · rw [indicator_of_mem (he.mpr h),indicator_of_mem h]
  rw [indicator_of_notMem (he.not.mpr h),indicator_of_notMem h]

theorem window_reindex {κ : Type} [Fintype κ] [DecidableEq κ]
    (d : ℝ) (G : Matrix ι ι ℝ) (e : κ ≃ ι) :
    windowTest d (G.submatrix e e) = windowTest d G := by
  have he : G.submatrix e e ∈ window d ↔ G ∈ window d := by
    simp only [window,mem_ofPred_eq,inv_submatrix_equiv,frob_submatrix_equiv]
  unfold windowTest
  by_cases h : G ∈ window d
  · rw [indicator_of_mem (he.mpr h),indicator_of_mem h]
  rw [indicator_of_notMem (he.not.mpr h),indicator_of_notMem h]

variable (n : ℕ)

def windowMass := ∫⁻ g,windowTest (n+1) g.val ∂realGLHaar (Fin n)

theorem windowMass_pos : 0 < windowMass n := by
  let V := {g : GL (Fin n) ℝ | frob g.val < n+1 ∧ frob g.inv < n+1}
  have hc : Continuous (frob (ι:=Fin n) (κ:=Fin n)) := by
    unfold frob
    apply Real.continuous_sqrt.comp
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply_apply i j).pow _
  have ho : IsOpen V :=
    (isOpen_lt (hc.comp Units.continuous_val) continuous_const).inter
      (isOpen_lt (hc.comp (Units.continuous_val.comp continuous_inv)) continuous_const)
  have he : frob (1 : Matrix (Fin n) (Fin n) ℝ) < n+1 := by
    have hh : frob (1 : Matrix (Fin n) (Fin n) ℝ) ≤ n := by
      have h : ∀ i j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
        intro i j
        by_cases h : i = j <;> simp [Matrix.one_apply,h]
      simpa only [Fintype.card_fin,← sq,Real.sqrt_sq (Nat.cast_nonneg _),mul_one]
        using frob_le_of_entries zero_le_one h
    linarith
  have hp := ho.measure_pos (realGLHaar (Fin n)) (show V.Nonempty from ⟨1,he,he⟩)
  unfold windowMass windowTest
  change 0 < ∫⁻ g,(Units.val ⁻¹' window (n+1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) g
    ∂realGLHaar (Fin n)
  rw [lintegral_indicator ((measurable_window _).preimage
    real_val_embedding.measurable)]
  simp only [setLIntegral_const,one_mul]
  apply hp.trans_le
  apply measure_mono
  intro g hg
  change frob g.val ≤ _ ∧ frob g.val⁻¹ ≤ _
  rw [← Matrix.coe_units_inv]
  exact ⟨hg.1.le,hg.2.le⟩

end
end Matrices.Prescribed
