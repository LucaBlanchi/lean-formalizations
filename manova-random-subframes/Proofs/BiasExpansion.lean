module

public import Proofs.BiasModel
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

variable {m : Option ℕ} {Q : Mat ι} {u : ℂ}

def countTerm (m : Option ℕ) (r : ℕ) : ℂ :=
  (1-(fixedTerm m:ℂ))*r - (if r=1 then 1 else 0) - (if r=2 then 2 else 0)
def loopTerm (Q : Mat ι) (r : ℕ) : ℂ := if r=0 then 0 else trace (square Q ^ r)
def predicted (m : Option ℕ) (Q : Mat ι) (x : ℝ) (j : ℕ) : ℂ :=
  if j%2 = 0 then (countTerm m (j/2) + loopTerm Q (j/2))*x^(j/2) else 0

theorem regular_series (m : Option ℕ) (hu : ‖u‖ < 1) :
    HasSum (fun r => countTerm m r*u^r) (regularPart m u) := by
  have hh := (((hasSum_coe_mul_geometric_of_norm_lt_one hu).mul_left (1-(fixedTerm m:ℂ))).sub
    (hasSum_ite_eq (1:ℕ) u)).sub (hasSum_ite_eq (2:ℕ) (2*u^2))
  convert! hh using 1
  funext r
  by_cases h : r=1
  · subst r;simp [countTerm];ring
  by_cases h2 : r=2
  · subst r;simp [countTerm];ring
  simp [countTerm,h,h2,mul_assoc]

namespace Phases
variable [Nonempty ι] (h : Phases Q)

theorem phase_series (hu : ‖u‖ < 1) :
    HasSum (fun r => loopTerm Q r*u^r) (h.phasePart u) := by
  have he (i : ι) := (hasSum_geometric_of_norm_lt_one ((h.root_mul u i).trans_lt hu)).sub
    (hasSum_ite_eq (0:ℕ) (1:ℂ))
  convert! hasSum_sum (s:=univ) (fun i _ => he i) using 1
  funext r
  by_cases hr : r=0
  · simp [hr,loopTerm]
  simp only [loopTerm,ite_eq_right hr,h.traces,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_pow,mul_comm]

theorem model_series (m : Option ℕ) (x : ℝ) :
    Series (h.model m x) (predicted m Q x) := by
  have hc : Continuous (fun z : ℂ => ‖z^2*x‖) := by fun_prop
  have ht : ∀ᶠ z : ℂ in 𝓝 0, ‖z^2*x‖ < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)^2*x‖ < 1))
  filter_upwards [ht] with z hz
  let f (r : ℕ) := predicted m Q x r*z^r
  have h1 : HasSum (fun k => f (2*k)) (h.model m x z) := by
    convert! (regular_series m hz).add (h.phase_series hz) using 1
    funext k
    simp [f,predicted,mul_pow,pow_mul];ring
  have h2 : HasSum (fun k => f (2*k+1)) 0 := by
    simp [f,predicted]
  simpa only [add_zero] using h1.even_add_odd (f:=f) h2
end Phases

end Bias

end ManovaMoments
