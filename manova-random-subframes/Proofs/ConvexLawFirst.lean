module

public import Proofs.ConvexLawForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable [Nonempty ι] {m : Option ℕ} (hv : Valid (Fintype.card ι) p m)
include hv

theorem Valid.trace (A : Mat ι) :
    meanN p m (fun b => rt ((mask 0 b)ᴴ*A*mask 0 b)) = p*rt A/Fintype.card ι := by
  have he (b : Bits ι) : rt ((mask 0 b)ᴴ*A*mask 0 b) =
      ∑ i, (A i i * bit 0 (b i)).re := by
    rw [rt,mask_star,trace_mul_cycle,mask_idem,trace_mul_comm]
    simp only [Matrix.trace,Matrix.diag_apply,mask,Complex.re_sum,mul_diagonal]
  simp_rw [he]
  cases m with
  | none =>
    have hh (i : ι) : E p (fun b => (A i i * bit 0 (b i)).re) = p*(A i i).re := by
      simpa only [E_const] using E_active p (fun _ => A i i) i
    simp only [meanN,E_sum,hh,rt,Matrix.trace,Matrix.diag_apply,Complex.re_sum,Finset.mul_sum]
  | some k =>
    have hh (S : Finset ι) : (∑ i, (A i i * bit 0 (bitsOf S i)).re) = ∑ i ∈ S, (A i i).re := by
      simp [bitsOf,bit,apply_ite]
    simp only [meanN,hh,ave_weight _ (hv.size (k:=k) rfl),←hv.count k rfl]
    have hn : (0:ℝ) < Fintype.card ι := by positivity
    simp only [rt,trace,Complex.re_sum,Matrix.diag_apply]
    field_simp

omit [DecidableEq κ] in
theorem Valid.obs_id (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι) :
    obs p m F id = p := by
  have ht (b : Bits ι) : sampleTest F id b = rt ((mask 0 b)ᴴ*(Fᴴ*F)*mask 0 b) := by
    rw [sampleTest,←spec_rt,spec_id,subgram_factor]
  simp only [obs,ht,hv.trace,he,mul_div_cancel_right₀ _ (show (Fintype.card ι:ℝ) ≠ 0 by positivity)]

omit [DecidableEq κ] in
theorem Valid.obs_one (F : Matrix κ ι ℂ) :
    obs p m F (fun _ => 1) = 1 := by
  simp [obs,sampleTest,test,hv.const]

theorem Valid.response_one (V : Matrix κ ι ℂ) (hV : V*Vᴴ=1) (γ : ℝ) (d : κ → ℝ)
    (hd : ∑ i, d i = 0) : response p m γ V d (fun _ => 1) = 0 := by
  have ht (b : Bits ι) : direction V d b = (mask 0 b)ᴴ*sandwich V d*mask 0 b := by
    rw [direction,sandwich,sandwich,conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp [response,score,spec_const,ht,hv.trace,sandwich_trace _ hV,hd]

end ConvexLaw

end ManovaMoments
