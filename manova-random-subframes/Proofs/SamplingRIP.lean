module

public import Proofs.SamplingControl
public import Proofs.SamplingEmpirical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

def rise (v x : ℝ) := max (x-v) 0

def success (F : Matrix κ ι ℂ) (δ : ℝ) :=
  {b | ‖subgram F b - mask 0 b‖ ≤ δ}

omit [Fintype ι] in
theorem mask_rest (b : Bits ι) : PosSemidef (1-mask 0 b) := by
  rw [mask,←diagonal_one,diagonal_sub]
  apply posSemidef_diagonal_iff.mpr
  intro i
  cases b i <;> simp [bit]

theorem mask_rt (b : Bits ι) : rt (mask 0 b) = pop b := by
  rw [pop_sum]
  simp [rt,trace,bit,mask]

variable {δ : ℝ} [Nonempty ι]

omit [DecidableEq κ] in
theorem low_success (F : Matrix κ ι ℂ) (b : Bits ι) (hδ : δ ≤ 1) (hs : b ∈ success F δ) :
    center F (hinge (1-δ)) (hinge (1-δ) 0) 0 b ≤ 0 := by
  obtain ⟨S,hS,_,he⟩ := lower_hinge (subgram_psd F b) (1-δ)
  have hh := posSemidef_self_mul_conjTranspose S
  have ht := trace_pos_mul hS (mask_rest b)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    rt_sub,rt_sub,rt_sub,rt_one,mask_rt] at ht
  have hv := (abs_le.mp (jump_control F b hh hs)).1
  have h0 := sub_nonneg.mpr hδ
  rw [center,sampleTest,he,hinge,sub_zero,max_eq_left h0]
  linarith [mul_le_mul_of_nonneg_left ht h0]

omit [DecidableEq κ] [Nonempty ι] in
theorem rise_formula (F : Matrix κ ι ℂ) (b : Bits ι) (v : ℝ) :
    sampleTest F (rise v) b = sampleTest F (hinge v) b + rt (subgram F b) - Fintype.card ι*v := by
  have he : rise v = fun x => hinge v x + x - v := by
    funext x
    unfold hinge rise
    rcases le_total x v with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)];ring
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)];ring
  have hh : test (subgram_psd F b) id = rt (subgram F b) := by rw [←spec_rt,spec_id]
  rw [he,sampleTest,sampleTest,←hh,test,test,test,sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  rfl

omit [DecidableEq κ] in
theorem high_success (F : Matrix κ ι ℂ) (b : Bits ι) (hδ : 0 ≤ δ) (hs : b ∈ success F δ) :
    center F (rise (1+δ)) (rise (1+δ) 0) 0 b ≤ 0 := by
  obtain ⟨S,hS,_,he⟩ := lower_hinge (subgram_psd F b) (1+δ)
  have ht := trace_pos_mul hS (mask_rest b)
  rw [Matrix.mul_sub,Matrix.mul_one,rt_sub] at ht
  have hv := (abs_le.mp (jump_control F b hS hs)).2
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.one_mul,rt_sub,rt_sub] at hv
  rw [Matrix.sub_mul,Matrix.one_mul,rt_sub,rt_sub,rt_one] at ht
  have h0 : 0 ≤ 1+δ := by positivity
  rw [center,rise_formula,sampleTest,he,rise,max_eq_right (sub_nonpos.mpr h0)]
  linarith [mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) h0]

end Sampling

end ManovaMoments
