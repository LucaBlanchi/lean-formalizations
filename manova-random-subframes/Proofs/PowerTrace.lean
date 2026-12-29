module

public import Proofs.PowerInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem power_input_sum (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    ∑ i, (x i:ℝ)*powerDiag F i x = Fintype.card κ - rt (powerW F x) := by
  have he : powerW F x * powerMatrix F x = 1-powerW F x := by
    have hh := powerW_right F x
    rw [Matrix.mul_add,Matrix.mul_one] at hh
    rw [eq_sub_iff_add_eq,add_comm,hh]
  have hw : rt (powerW F x * powerMatrix F x) = Fintype.card κ - rt (powerW F x) := by
    rw [he,rt,trace_sub,trace_one,Complex.sub_re,Complex.natCast_re];rfl
  rw [←hw,rt,powerMatrix,trace_mul_cycle',←Matrix.mul_assoc,←Matrix.mul_assoc,
    trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_diagonal,mul_comm]
  simp [powerDiag,val,coord]

theorem power_output_sum (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) (hf : F*Fᴴ = ((γ⁻¹:ℝ):ℂ) • (1:Mat κ)) :
    ∑ i, powerDiag F i x = γ⁻¹*rt (powerW F x) := by
  rw [show (∑ i, powerDiag F i x) = rt (Fᴴ*powerW F x*F) from (rt_val _ _).symm,
    rt,trace_mul_cycle,hf,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
  simp [rt]

theorem power_trace_bounds (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    0 ≤ rt (powerW F x) ∧ rt (powerW F x) ≤ Fintype.card κ := by
  have hn : 0 ≤ ∑ i, (x i:ℝ)*powerDiag F i x :=
    sum_nonneg fun i _ => mul_nonneg (x i).2 (val_pos (powerW_psd _ _) _ _)
  rw [power_input_sum] at hn
  exact ⟨(Complex.nonneg_iff.mp (powerW_psd F x).trace_nonneg).1,sub_nonneg.mp hn⟩

theorem power_trace_integrable (F : Matrix κ ι ℂ) :
    Integrable (fun x => rt (powerW F x)) (Measure.pi (fun _ : ι => μ)) := by
  apply Integrable.of_bound (C:=Fintype.card κ)
  · apply Continuous.aestronglyMeasurable
    exact Complex.continuous_re.comp (powerW_cont F).matrix_trace
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (power_trace_bounds _ _).1]
    exact (power_trace_bounds _ _).2

theorem power_entry_integrable (F : Matrix κ ι ℂ) (i : ι) (hg : 0 < γ)
    (hf : F*Fᴴ = ((γ⁻¹:ℝ):ℂ) • (1:Mat κ)) :
    Integrable (powerDiag F i) (Measure.pi (fun _ : ι => μ)) ∧
    Integrable (fun x => (x i:ℝ)*powerDiag F i x) (Measure.pi (fun _ : ι => μ)) := by
  have hp (x : ι → ℝ≥0) (j : ι) : 0 ≤ powerDiag F j x := val_pos (powerW_psd _ _) _ _
  have hx (x : ι → ℝ≥0) (j : ι) : 0 ≤ (x j:ℝ)*powerDiag F j x := mul_nonneg (x j).2 (hp x j)
  constructor
  · apply Integrable.of_bound (powerDiag_cont _ _).aestronglyMeasurable (γ⁻¹ * Fintype.card κ)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hp x i)]
    apply (single_le_sum (f:=fun j => powerDiag F j x) (fun j _ => hp x j) (mem_univ i)).trans
    rw [power_output_sum _ _ hf]
    exact mul_le_mul_of_nonneg_left (power_trace_bounds _ _).2 (by positivity)
  have hc : Continuous (fun x => (x i:ℝ)*powerDiag F i x) := (NNReal.continuous_coe.comp (continuous_apply i)).mul (powerDiag_cont F i)
  apply Integrable.of_bound hc.aestronglyMeasurable (Fintype.card κ)
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (hx x i)]
  apply (single_le_sum (f:=fun j => (x j:ℝ)*powerDiag F j x) (fun j _ => hx x j) (mem_univ i)).trans
  rw [power_input_sum]
  exact sub_le_self _ (power_trace_bounds _ _).1

end ManovaMoments
