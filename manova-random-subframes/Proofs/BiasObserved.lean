module

public import Proofs.BiasExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {m : Option ℕ}

def observed (m : Option ℕ) (A : Mat ι) (p t : ℝ) (j : ℕ) : ℂ :=
  if j = 0 then 0 else (-(t:ℂ))^j * avg m p (fun b => trace ((A * mask p b)^j))

theorem Regular.identity (h : Regular P γ p z C) (hf : Flat γ P) (b : Bits ι) :
    response P γ p z b = trace (pencil (off γ P) p z b)⁻¹ - Fintype.card ι := by
  let M := pencil (off γ P) p z b
  have hh : M⁻¹ * (z • (off γ P*mask p b)) = 1-M⁻¹ := by
    have hu := unit_left (h.pencil_unit hf b)
    change M⁻¹ * (1+z • (off γ P*mask p b)) = 1 at hu
    rw [Matrix.mul_add,Matrix.mul_one] at hu
    exact eq_sub_of_add_eq' hu
  rw [response,h.core_formula hf,Matrix.mul_assoc,Matrix.smul_mul,hh,trace_sub,trace_one,neg_sub]

theorem Regular.analytic (h : Regular P γ p (t*z) C) (b : Bits ι) :
    DifferentiableAt ℂ (fun w : ℂ => response P γ p (t*w) b) z := by
  let K (w : ℂ) := kernel P γ p (t*w) b
  have hk : DifferentiableAt ℂ K z := by unfold K kernel;fun_prop
  have hh : DifferentiableAt ℂ (fun w => (K w)⁻¹) z := by
    have hu : IsUnit (K z) := h.unit b
    simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using
      (hasFDerivAt_ringInverse (𝕜:=ℂ) hu.unit).differentiableAt.comp z hk
  let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have hg : DifferentiableAt ℂ (fun w : ℂ =>
      ((scale γ:ℂ)*(t*w)) • (K w)⁻¹ * mask p b) z :=
    ((show DifferentiableAt ℂ (fun w : ℂ => (scale γ:ℂ)*(t*w)) z by fun_prop).smul hh).mul_const _
  exact (L.differentiableAt.comp z hg).neg

theorem Box.diff_signal (h : Box a γ p t) (hf : Flat γ P) (hz : z ∈ tube a) (m : Option ℕ) :
    DifferentiableAt ℂ (signalBias m P γ p t) z := by
  have hg := (h.terminal hf hz).analytic
  cases m with
  | none => exact DifferentiableAt.fun_sum fun b _ => (hg b).const_mul _
  | some k =>
    exact (DifferentiableAt.fun_sum (u:=layer ι k) fun S _ => hg (bitsOf S)).div_const _

theorem Box.series (h : Box a γ p t) (hf : Flat γ P) (m : Option ℕ) :
    Series (signalBias m P γ p t) (observed m (off γ P) p t) := by
  have hz : ∀ᶠ z : ℂ in 𝓝 0, z ∈ tube a := by
    have hp := h.positive
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by unfold radius;positivity : 0 < radius a)] with z hz
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using mem_ball_iff_norm.mp hz⟩
  have hs : ∀ᶠ z : ℂ in 𝓝 0, ‖(t:ℂ)*z‖ < 1 :=
    (show ContinuousAt (fun z : ℂ => ‖(t:ℂ)*z‖) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp : ‖(t:ℂ)*0‖ < 1))
  filter_upwards [hz,hs] with z hz hs
  let A := off γ P
  let v (b : Bits ι) (j : ℕ) : ℂ :=
    if j=0 then 0 else (-(t:ℂ))^j * trace ((A*mask p b)^j)*z^j
  have hh (b : Bits ι) : HasSum (v b) (response P γ p (t*z) b) := by
    let B := A * mask p b
    have hb : ‖B‖ ≤ 1 := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (off_bound hf ⟨h.g.le,h.gc.le⟩)).trans (mask_bound ⟨h.prob.le,h.q.le⟩ b))
    have hg : ‖(-((t:ℂ)*z)) • B‖ < 1 := by
      rw [norm_smul,norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt hs
    have ht := hasSum_geom_series_inverse _ hg
    rw [←Matrix.nonsing_inv_eq_ringInverse,neg_smul,sub_neg_eq_add] at ht
    let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
    have he := (ht.map L L.continuous).sub (hasSum_ite_eq (0:ℕ) (Fintype.card ι:ℂ))
    rw [(h.terminal hf hz).identity hf]
    convert! he using 1
    funext j
    change v b j = trace ((-(((t:ℂ)*z) • B))^j) - _
    by_cases hj : j=0
    · simp [hj,v]
    unfold v
    rw [ite_eq_right hj,←neg_smul,smul_pow,trace_smul,smul_eq_mul,ite_eq_right hj,sub_zero,
      ←neg_mul,mul_pow]
    unfold B;ring
  cases m with
  | none =>
    convert! hasSum_sum (s:=univ) (fun b _ => (hh b).mul_left (mass p b:ℂ)) using 1
    funext j
    by_cases hj : j=0
    · simp [observed,hj,v]
    simp only [observed,avg,mean,v,ite_eq_right hj,Finset.sum_mul,Finset.mul_sum,A]
    exact sum_congr rfl fun _ _ => by ring
  | some k =>
    convert! (hasSum_sum (s:=layer ι k) (fun S _ => hh (bitsOf S))).div_const ((layer ι k).card:ℂ) using 1
    funext j
    by_cases hj : j=0
    · simp [observed,hj,v]
    simp only [observed,avg,layerMean,v,ite_eq_right hj,A,←Finset.sum_mul,←Finset.mul_sum]
    ring

end Bias

end ManovaMoments
