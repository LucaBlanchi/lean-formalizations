module

public import Matrices.AdelicArchSplit
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveArchBall (z : mixedEmbedding.mixedSpace K) :=
  (Set.pi Set.univ (fun i => Metric.ball (0:ℝ) ‖z.1 i‖)) ×ˢ
  (Set.pi Set.univ (fun i => Metric.ball (0:ℂ) ‖z.2 i‖))

def additiveArchWeight (z : mixedEmbedding.mixedSpace K) : ℝ≥0∞ :=
  (∏ i, ENNReal.ofReal ‖z.1 i‖) * ∏ i, (ENNReal.ofReal ‖z.2 i‖)^2

theorem additiveArchBall_open (z : mixedEmbedding.mixedSpace K) : IsOpen (additiveArchBall z) :=
  (isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball)).prod
    (isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball))

theorem additiveArchBall_volume (z : mixedEmbedding.mixedSpace K) :
    volume (additiveArchBall z) = additiveArchWeight z *
      volume (additiveArchBall (K:=K) 1) := by
  simp only [additiveArchBall,additiveArchWeight,Measure.volume_eq_prod,Measure.prod_prod,
    volume_pi,Measure.pi_pi,Real.volume_ball,Complex.volume_ball,
    Prod.fst_one,Prod.snd_one,Pi.one_apply,norm_one,ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),Finset.prod_mul_distrib,mul_one]
  ac_rfl

theorem additiveArchBall_pos (K : Type*) [Field K] [NumberField K] :
    0 < volume (additiveArchBall (K:=K) 1) := by
  apply (additiveArchBall_open _).measure_pos volume
  exact ⟨0,fun _ _ => by simp,fun _ _ => by simp⟩

theorem additiveArchBall_finite (K : Type*) [Field K] [NumberField K] :
    volume (additiveArchBall (K:=K) 1) ≠ ∞ := by
  simp only [additiveArchBall,Measure.volume_eq_prod,Measure.prod_prod,volume_pi,
    Measure.pi_pi,Real.volume_ball,Complex.volume_ball]
  exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    (ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)

omit [NumberField K] in
theorem additiveArchBall_mul (z : (mixedEmbedding.mixedSpace K)ˣ)
    (x : mixedEmbedding.mixedSpace K) :
    z.val * x ∈ additiveArchBall z.val ↔ x ∈ additiveArchBall 1 := by
  have hr (i : RealPlaces K) : z.val.1 i ≠ 0 := by
    intro h
    have hh := congrArg (fun y : mixedEmbedding.mixedSpace K => y.1 i) z.val_inv
    change z.val.1 i * z.inv.1 i = 1 at hh
    rw [h,zero_mul] at hh
    exact zero_ne_one hh
  have hc (i : ComplexPlaces K) : z.val.2 i ≠ 0 := by
    intro h
    have hh := congrArg (fun y : mixedEmbedding.mixedSpace K => y.2 i) z.val_inv
    change z.val.2 i * z.inv.2 i = 1 at hh
    rw [h,zero_mul] at hh
    exact zero_ne_one hh
  simp only [additiveArchBall,Set.mem_prod,Set.mem_pi,Set.mem_univ,forall_true_left,
    mem_ball_zero_iff,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,norm_mul,Prod.fst_one,Prod.snd_one,
    Pi.one_apply,norm_one]
  exact and_congr (forall_congr' fun i => mul_lt_iff_lt_one_right (norm_pos_iff.mpr (hr i)))
    (forall_congr' fun i => mul_lt_iff_lt_one_right (norm_pos_iff.mpr (hc i)))

end
end Matrices
