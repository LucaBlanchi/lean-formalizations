module

public import Proofs.CGStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace CG
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {A : Mat ι} {K ρ η : ℝ} {x y u v p r b : ι → ℂ}

def Invariant (A : Mat ι) (x : ι → ℂ) (s : (ι → ℂ) × (ι → ℂ) × (ι → ℂ)) :=
  s.2.1=A *ᵥ (x-s.1) ∧ pair s.2.1 s.2.2=pair s.2.1 s.2.1 ∧
    pair s.2.1 (A *ᵥ s.2.2)=cost A s.2.2

theorem progress (h : Bounds A K) (s : (ι → ℂ) × (ι → ℂ) × (ι → ℂ)) (hs : Invariant A x s) :
    Invariant A x (step A s) ∧ cost A (x-(step A s).1) ≤ (1-1/K)*cost A (x-s.1) := by
  obtain ⟨hy,hr,hp⟩ := hs
  constructor
  · refine ⟨?_,conjugate h hr hp rfl rfl⟩
    simp only [step,←sub_sub,mulVec_sub,mulVec_smul]
    rw [hy,mulVec_sub]
  simp only [step,←sub_sub]
  exact decrease h _ hy hr hp

theorem convergence (h : Bounds A K) (x : ι → ℂ) (j : ℕ) :
    cost A (x-(run A (A *ᵥ x) j).1) ≤ (1-1/K)^j * cost A x := by
  have hh : 0 ≤ 1-1/K := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h.one |>.trans
    (by norm_num))
  suffices Invariant A x (run A (A *ᵥ x) j) ∧
      cost A (x-(run A (A *ᵥ x) j).1) ≤ (1-1/K)^j * cost A x from this.2
  induction j with
  | zero => simp [run,Invariant,cost]
  | succ j ih =>
    rw [show run A (A *ᵥ x) (j+1) = step A (run A (A *ᵥ x) j) from iterate_succ_apply' ..]
    obtain ⟨hs,hv⟩ := progress h _ ih.1
    rw [pow_succ',mul_assoc]
    exact ⟨hs,hv.trans (mul_le_mul_of_nonneg_left ih.2 hh)⟩

theorem logarithmic (h : Bounds A K) (x : ι → ℂ) (j : ℕ) (he : 0 < η)
    (hj : 2*K*Real.log (1/η) ≤ j) :
    cost A (x-(run A (A *ᵥ x) j).1) ≤ η^2 * cost A x := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one h.one
  have hh : 0 ≤ 1-1/K := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h.one |>.trans
    (by norm_num))
  have hs : 1-1/K ≤ Real.exp (-(1/K)) := by linarith [Real.add_one_le_exp (-(1/K))]
  refine (convergence h x j).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hh hs j).trans ?_) (cost_pos h x))
  rw [←Real.exp_nat_mul,←Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,
    Real.log_pow]
  rw [one_div,Real.log_inv] at hj
  push_cast
  field_simp
  linarith


end CG

end ManovaMoments
