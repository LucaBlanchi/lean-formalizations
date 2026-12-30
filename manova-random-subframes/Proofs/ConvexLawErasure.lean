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

omit [DecidableEq κ] in
theorem sample_kernel (F : Matrix κ ι ℂ) (b : Bits ι) (hr : 0 ≤ ρ) :
    sampleTest F (kernel ρ) b = rt (R (subgram F b) ρ) := by
  rw [sampleTest,←spec_rt]
  exact congrArg rt (spec_resolvent (subgram_psd F b) hr)

theorem kernel_eq (F : Matrix κ ι ℂ) (b : Bits ι) (hr : 0 ≤ ρ) :
    sampleTest F (kernel ρ) b = Fintype.card ι - rt (mask 0 b) +
      rt (mask 0 b * (normal ((((Real.sqrt ρ:ℝ):ℂ) • F)*mask 0 b))⁻¹) := by
  let X := (((Real.sqrt ρ:ℝ):ℂ) • F)*mask 0 b
  have he : Xᴴ*X = (ρ:ℂ) • subgram F b := by
    unfold X
    rw [Matrix.smul_mul,scaled_gram _ hr]
    rfl
  have hx : mask 0 b * Xᴴ = Xᴴ := by
    unfold X
    rw [conjTranspose_mul,mask_star,←Matrix.mul_assoc,mask_idem]
  rw [sample_kernel F b hr,R,←he]
  change rt ((1+Xᴴ*X)⁻¹) = _ + rt (mask 0 b * (normal X)⁻¹)
  rw [normal,woodbury,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc (mask 0 b),
    ←Matrix.mul_assoc (mask 0 b),hx,rt_sub,rt_one,rt_sub]
  ring

variable [Nonempty ι]

theorem independent (F : Matrix κ ι ℂ) (hp : 0 < p) (hr : 0 ≤ ρ) :
    obs p none F (kernel ρ) = 1-p + p * erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  simp only [obs,meanN,kernel_eq F _ hr,E_add,E_sub,E_const,size_mean,erasure]
  field_simp

theorem fixed {k : ℕ} (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1)
    (hk : (Fintype.card ι:ℝ)*p=k) (hr : 0 ≤ ρ) :
    obs p (some k) F (kernel ρ) = 1-p + p * uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hl : k ≤ Fintype.card ι := by
    exact_mod_cast (show (k:ℝ) ≤ Fintype.card ι by
      rw [←hk];exact mul_le_of_le_one_right hn.le hq.le)
  have he (S : Finset ι) (hS : S ∈ layer ι k) :
      rt (mask 0 (bitsOf S)) = k := by
    rw [←(mem_layer S).mp hS]
    simp [rt,trace,mask,bit,bitsOf]
  have hc : ((layer ι k).card:ℝ) ≠ 0 := (layer_pos hl).ne'
  simp only [obs,meanN,kernel_eq F _ hr,ave,sum_add_distrib,sum_sub_distrib,
    sum_congr (s₁:=layer ι k) rfl he,uniformErasure,sum_const,nsmul_eq_mul,←hk]
  field_simp

end ConvexLaw

end ManovaMoments
