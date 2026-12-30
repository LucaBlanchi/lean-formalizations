module

public import Proofs.BiasScale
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

namespace Scenario
variable (u : Scenario a)

def μ (r : ℕ) := (u.L:ℂ)^r * moment u.m u.n u.p r
theorem μ_zero : u.μ 0 = 1 := by simp [μ,moment]
theorem μ_one : u.μ 1 = 0 := by simp [μ,moment]
theorem μ_two : u.μ 2 = -fixedTerm u.m * (bernVar u.p:ℂ) := by
  have hn : (u.n:ℂ)-1 ≠ 0 := u.L_sqC ▸ pow_ne_zero 2 u.L_nz
  simp only [μ,moment,u.L_sqC,Nat.cast_zero,zero_add,mul_one,mul_zero]
  field_simp

theorem μ_step (r : ℕ) :
    u.μ (r+2) = -(fixedTerm u.m:ℂ) * (r+1) *
      (((u.n:ℂ)-1)/((u.n:ℂ)-(r+1))) *
      (skew u.p * u.μ (r+1) * (u.L:ℂ)⁻¹ + bernVar u.p * u.μ r) := by
  have hi := u.L_nz
  rw [μ,moment.eq_3,μ,μ,←u.L_sqC,pow_add,pow_add]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem μ_bound (a : ℝ) (r : ℕ) : Bound (fun u : Scenario a => u.μ r) := by
  induction r using Nat.twoStepInduction with
  | zero => simp_rw [μ_zero]; exact Bound.const _
  | one => simp_rw [μ_one]; exact Bound.const _
  | more r ih ih' =>
    have h1 : Bound (fun u : Scenario a => -(fixedTerm u.m:ℂ)) :=
      Bound.of_le 1 fun u => by unfold fixedTerm;split <;> simp
    have h2 : Bound (fun u : Scenario a => ((u.n:ℂ)-1)/((u.n:ℂ)-(r+1))) := by
      apply Bound.of_limit (z:=1)
      simpa using ratioC_limit a 1 (r+1)
    have h3 : Bound (fun u : Scenario a => skew u.p) := Bound.of_le 1 fun u => u.density.sl
    have h4 : Bound (fun u : Scenario a => bernVar u.p) := Bound.of_le 1 fun u => u.density.vr
    simp_rw [μ_step]
    exact (((h1.mul (.const _)).mul h2).mul
      (((h3.mul ih').mul (.of_limit (Linv a))).add (h4.mul ih)))

theorem μ_odd (a : ℝ) (r : ℕ) (ho : r%2=1) :
    Tendsto (fun u : Scenario a => u.μ r) (limit a) (𝓝 0) := by
  induction r using Nat.twoStepInduction with
  | zero => contradiction
  | one => simp_rw [μ_one]; exact tendsto_const_nhds
  | more r ih _ =>
    have h1 : Bound (fun u : Scenario a => -(fixedTerm u.m:ℂ)) :=
      Bound.of_le 1 fun u => by unfold fixedTerm;split <;> simp
    have h2 : Bound (fun u : Scenario a => ((u.n:ℂ)-1)/((u.n:ℂ)-(r+1))) := by
      apply Bound.of_limit (z:=1)
      simpa using ratioC_limit a 1 (r+1)
    have h3 : Bound (fun u : Scenario a => skew u.p) := Bound.of_le 1 fun u => u.density.sl
    have h4 : Bound (fun u : Scenario a => bernVar u.p) := Bound.of_le 1 fun u => u.density.vr
    simp_rw [μ_step]
    refine ((h1.mul (.const _)).mul h2).zero ?_
    simpa only [add_zero] using (((h3.mul (μ_bound a (r+1))).zero (Linv a)).add
      (h4.zero (ih (by omega))))
end Scenario


end Bias

end ManovaMoments
