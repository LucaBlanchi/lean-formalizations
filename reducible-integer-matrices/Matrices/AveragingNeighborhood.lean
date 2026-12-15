module

public import Matrices.IntegralGLDiscrete
public import Matrices.MatrixMeasure
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section


namespace Matrices
open Matrix MeasureTheory

open scoped Matrix.Norms.Operator in
theorem realGL_open_val (n : ℕ) :
    IsOpenMap (fun g : GL (Fin n) ℝ => g.val) := Units.isOpenMap_val

open scoped Matrix.Norms.Elementwise

/-- A fixed neighbourhood for averaging over integral changes of basis.
Both the matrix and its inverse are bounded in the entrywise sup norm. -/
theorem averaging_neighborhood (n : ℕ) :
    ∃ Ω : Set (Matrix (Fin n) (Fin n) ℝ), IsOpen Ω ∧ 1 ∈ Ω ∧
      0 < matrixVolume (Fin n) (Fin n) Ω ∧ matrixVolume (Fin n) (Fin n) Ω ≠ ⊤ ∧
      (∀ X ∈ Ω, IsUnit X ∧ ‖X‖ < 2 ∧ ‖X⁻¹‖ < 2) ∧
      Pairwise (fun g h : GL (Fin n) ℤ =>
        Disjoint ((· * (integralGLMap n g).val) '' Ω) ((· * (integralGLMap n h).val) '' Ω)) := by
  obtain ⟨U,hu,h1,hd⟩ := integralGL_disjoint_translates n
  let V := {g : GL (Fin n) ℝ | ‖g.val‖ < 2 ∧ ‖g⁻¹.val‖ < 2}
  have hv : IsOpen V := (isOpen_lt Units.continuous_val.norm continuous_const).inter
    (isOpen_lt Units.continuous_coe_inv.norm continuous_const)
  have hn : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ < 2 := by
    apply (Matrix.norm_lt_iff (by norm_num : (0 : ℝ) < 2)).mpr
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  let Ω := (fun g : GL (Fin n) ℝ => g.val) '' (U ∩ V)
  have ho : IsOpen Ω := realGL_open_val n _ (hu.inter hv)
  have hi : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Ω := ⟨1,⟨h1,hn,by simpa using hn⟩,rfl⟩
  have hb : ∀ X ∈ Ω, IsUnit X ∧ ‖X‖ < 2 ∧ ‖X⁻¹‖ < 2 := by
    rintro _ ⟨g,⟨_,hg⟩,rfl⟩
    exact ⟨g.isUnit,hg.1,by rw [Matrix.inv_eq_right_inv g.val_inv]; exact hg.2⟩
  refine ⟨Ω,ho,hi,ho.measure_pos _ ⟨1,hi⟩,?_,hb,?_⟩
  · have hs : Ω ⊆ {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, X i j ∈ Set.Icc (-2 : ℝ) 2} := by
      intro X hx i j
      have hh := (Matrix.norm_lt_iff (by norm_num : (0 : ℝ) < 2)).mp (hb X hx).2.1 i j
      rw [Real.norm_eq_abs] at hh
      exact abs_le.mp hh.le
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono hs)
    rw [matrixVolume_box]
    simp only [Real.volume_Icc]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  · intro g h hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
    exact Set.disjoint_left.mp (hd hne) ⟨x,hx.1,rfl⟩ ⟨y,hy.1,Units.ext he⟩

end Matrices
