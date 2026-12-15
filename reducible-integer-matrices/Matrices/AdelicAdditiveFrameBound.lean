module

public import Matrices.AdelicAdditiveFrameZero

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

theorem frame_bound_succ (hn : 0 < n) {I : Set ℝ} (hI : MeasurableSet I)
    {C : ℝ≥0∞} (ih : FrameBound K n a I C) :
    FrameBound K (n+1) (a+1) I
      (adelicSqrtDiscr K ^ (2*n+1) * (ENNReal.ofReal (primitiveLowerConstant K))⁻¹ * C) := by
  intro f hf
  let b : Fin (n+1) := ⟨1,by omega⟩
  have hb : 0 ≠ b := by simp [b,Fin.ext_iff]
  have hu := frame_column_step b hb hI ih hf
  rw [additive_column_ratio K b hb,lintegral_smul_measure,smul_eq_mul] at hu
  let d := adelicSqrtDiscr K
  let c := ENNReal.ofReal (primitiveLowerConstant K)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hk : d^(2*n+1) * c⁻¹ * (d⁻¹ ^ (2*n+1) * c) = 1 := by
    rw [mul_mul_mul_comm,← mul_pow,ENNReal.mul_inv_cancel (adelicSqrtDiscr_ne_zero K)
      (adelicSqrtDiscr_ne_top K),one_pow,one_mul,ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top]
  refine (frameAverage_unfold b hb hI hf).trans ?_
  let J := ∫⁻ g, frameMajorant b I f g ∂canonicalAdelicHaar K (n+1)
  have hh : (d⁻¹ ^ (2*n+1) * c) * J ≤ C * ∫⁻ Z, f Z ∂frameHaar K (n+1) (a+1) :=
    (mul_le_mul_left (mul_le_mul_right (primitiveFinite_mass K (n+1) (by omega)).1 _) _).trans hu
  have h := mul_le_mul_right hh (d^(2*n+1) * c⁻¹)
  rw [← mul_assoc,hk,one_mul,←mul_assoc] at h
  exact h

theorem frame_bound (K : Type*) [Field K] [NumberField K] (c a : ℕ) (hc : 0 < c)
    {I : Set ℝ} (hI : MeasurableSet I) :
    FrameBound K (c+a) a I (adelicSqrtDiscr K ^ ((c+a)^2-c^2) *
      (ENNReal.ofReal (primitiveLowerConstant K))⁻¹ ^ a * frameVolume K c I) := by
  induction a with
  | zero => simpa using frameAverage_zero K c hI
  | succ a ih =>
    have he : (c+a.succ)^2-c^2 = (2*(c+a)+1) + ((c+a)^2-c^2) := by
      have hh : c^2 ≤ (c+a)^2 := Nat.pow_le_pow_left (by omega) _
      rw [← Nat.add_sub_assoc hh,show 2*(c+a)+1+(c+a)^2 = (c+a.succ)^2 by rw [Nat.succ_eq_add_one]; ring]
    rw [he,pow_add,pow_succ' _ a]
    convert frame_bound_succ (by omega : 0 < c+a) hI ih using 1
    ac_rfl

end
end Matrices
