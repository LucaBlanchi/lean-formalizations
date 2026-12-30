module

public import Proofs.SamplingRIP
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

omit [DecidableEq κ] in
theorem unit_trace (F : Matrix κ ι ℂ) (hf : ∀ i, (Fᴴ*F) i i=1) (b : Bits ι) :
    rt (subgram F b) = pop b := by
  rw [subgram_factor,mask_star,rt,trace_mul_cycle,mask_idem,trace_mul_comm,←mask_rt b]
  simp [mask,rt,trace,mul_diagonal,hf]

omit [DecidableEq κ] in
theorem rise_jump (F : Matrix κ ι ℂ) (hf : ∀ i, (Fᴴ*F) i i=1) {v : ℝ} (hv : 0 ≤ v) :
    LipschitzBits (v+1+1) (sampleTest F (rise v)) := by
  intro b i
  rw [rise_formula,rise_formula,unit_trace F hf,unit_trace F hf,
    sub_sub_sub_cancel_right,add_sub_add_comm,jump_pop]
  exact (abs_add_le ..).trans (add_le_add (hinge_jump F hv b i) (abs_one.le))

theorem hinge_convex (v : ℝ) : ConvexOn ℝ (Set.Ici 0) (hinge v) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb he
  simp only [hinge,smul_eq_mul,max_le_iff]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (le_max_left (v-x) 0) ha,
    mul_le_mul_of_nonneg_left (le_max_left (v-y) 0) hb,congrArg (fun z => z*v) he],
    add_nonneg (mul_nonneg ha (le_max_right ..)) (mul_nonneg hb (le_max_right ..))⟩

theorem rise_convex (v : ℝ) : ConvexOn ℝ (Set.Ici 0) (rise v) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb he
  simp only [rise,smul_eq_mul,max_le_iff]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (le_max_left (x-v) 0) ha,
    mul_le_mul_of_nonneg_left (le_max_left (y-v) 0) hb,congrArg (fun z => z*v) he],
    add_nonneg (mul_nonneg ha (le_max_right ..)) (mul_nonneg hb (le_max_right ..))⟩

end Sampling

end ManovaMoments
