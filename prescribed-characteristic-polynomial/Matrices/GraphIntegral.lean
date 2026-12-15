module

public import Matrices.GraphEmbedding
public import Matrices.GraphCovolume

@[expose] public section


namespace Matrices
open Matrix Module Submodule MeasureTheory

variable {l k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (Fin l ⊕ Fin k) ℝ E) (Y : Matrix (Fin l) (Fin k) ℚ)
    (L : Submodule ℤ E) (hb : ∀ i, b i ∈ L)

include hb in
theorem graphColumn_integral (B : Matrix (Fin k) (Fin k) ℤ) (N : Matrix (Fin l) (Fin k) ℤ)
    (hN : Y * B.map (Int.castRingHom ℚ) = N.map (Int.castRingHom ℚ)) (j : Fin k) :
    (∑ i, (B i j : ℝ) • graphColumn b Y i) ∈ L := by
  have he (r : Fin l) : (∑ i, (B i j : ℝ) * (Y r i : ℝ)) = (N r j : ℝ) := by
    have hh := congrArg (Rat.castHom ℝ) (Matrix.ext_iff.mpr hN r j)
    simpa [Matrix.mul_apply, mul_comm] using hh
  simp only [graphColumn, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  apply L.add_mem
  · apply L.sum_mem
    intro i _
    rw [Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ (hb _)
  · rw [Finset.sum_comm]
    apply L.sum_mem
    intro i _
    rw [← Finset.sum_smul, he, Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ (hb _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]

omit [DiscreteTopology L] [MeasurableSpace E] [BorelSpace E] in
include hb in
theorem graphSpace_isZLattice (B : Matrix (Fin k) (Fin k) ℤ) (N : Matrix (Fin l) (Fin k) ℤ)
    (hd : B.det ≠ 0) (hN : Y * B.map (Int.castRingHom ℚ) = N.map (Int.castRingHom ℚ))
    [inst : DiscreteTopology (L.comap ((graphSpace b Y).subtype.restrictScalars ℤ))] :
    IsZLattice ℝ (L.comap ((graphSpace b Y).subtype.restrictScalars ℤ)) := by
  unfold graphSpace at inst ⊢
  apply section_isZLattice_of_det_columns (graphColumn_independent b Y) L
    (B.map (Int.castRingHom ℝ)) _ (graphColumn_integral b Y L hb B N hN)
  rw [show (B.map (Int.castRingHom ℝ)).det = (B.det : ℝ) from (RingHom.map_det _ _).symm]
  exact_mod_cast hd

include hb in
theorem graphSpace_covolume (B : Matrix (Fin k) (Fin k) ℤ) (N : Matrix (Fin l) (Fin k) ℤ)
    (hd : B.det ≠ 0) (hN : Y * B.map (Int.castRingHom ℚ) = N.map (Int.castRingHom ℚ)) :
    ZLattice.covolume (L.comap ((graphSpace b Y).subtype.restrictScalars ℤ)) ≤
      |(B.det : ℝ)| * ∏ j, ‖graphColumn b Y j‖ := by
  have he : (B.map (Int.castRingHom ℝ)).det = (B.det : ℝ) := (RingHom.map_det _ _).symm
  rw [← he]
  exact section_covolume_le_det_mul_prod_norm (graphColumn_independent b Y) L
    (B.map (Int.castRingHom ℝ)) (by rw [he]; exact_mod_cast hd)
    (graphColumn_integral b Y L hb B N hN)

end Matrices
