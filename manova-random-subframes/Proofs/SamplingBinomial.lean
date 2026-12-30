module

public import Proofs.ConvexLawMean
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

def bin (n : ℕ) (p : ℝ) (j : ℕ) :=
  (n.choose j:ℝ)*p^j*(1-p)^(n-j)

variable {j k n : ℕ}

theorem bin_step (p : ℝ) (h : j<n) :
    bin n p (j+1)*((j+1:ℝ)*(1-p)) = bin n p j * ((n-j:ℝ)*p) := by
  have he : n.choose (j+1)*(j+1) = n.choose j * (n-j) := by
    cases n with
    | zero => omega
    | succ n =>
      rw [←Nat.add_one_mul_choose_eq,←Nat.choose_mul_succ_eq]
      exact Nat.mul_comm ..
  have hh : (n.choose (j+1):ℝ)*(j+1) = (n.choose j:ℝ)*(n-j) := by
    rw [←Nat.cast_sub h.le]
    exact_mod_cast he
  rw [bin,bin,show n-j=n-(j+1)+1 by omega,pow_succ,pow_succ]
  linear_combination p^j * p * (1-p)^(n-(j+1)) * (1-p) * hh

theorem bin_max (hp : 0 < p) (hq : p < 1) (hk : (n:ℝ)*p=k) (hj : j≤n) :
    bin n p j ≤ bin n p k := by
  have hq' := sub_pos.mpr hq
  have hk' : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by rw [←hk];nlinarith)
  have he (r : ℕ) : 0 ≤ bin n p r := by unfold bin; positivity
  rcases le_total j k with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj' ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0<(j+1:ℝ)*(1-p) by positivity)
      rw [bin_step p (by omega)]
      apply mul_le_mul_of_nonneg_left _ (he _)
      have hh : (j:ℝ)+1 ≤ k := by exact_mod_cast hj'
      nlinarith
  induction h with
  | refl => exact le_rfl
  | @step j h ih =>
    apply le_trans _ (ih (by omega))
    apply le_of_mul_le_mul_right _ (show 0<(j+1:ℝ)*(1-p) by positivity)
    rw [bin_step p (by omega)]
    apply mul_le_mul_of_nonneg_left _ (he _)
    have hh : (k:ℝ) ≤ j := by exact_mod_cast h
    nlinarith

theorem bin_peak (hp : 0 < p) (hq : p < 1) (hk : (n:ℝ)*p=k) :
    1 ≤ ((n:ℝ)+1)*bin n p k := by
  have he : ∑ j ∈ range (n+1), bin n p j = 1 := by
    simpa [bin,mul_comm,mul_left_comm,mul_assoc] using (add_pow p (1-p) n).symm
  conv_lhs => rw [←he]
  exact (sum_le_sum (s:=range (n+1)) (fun j hj => bin_max hp hq hk (Nat.le_of_lt_succ
    (mem_range.mp hj)))).trans (by simp)

end Sampling

end ManovaMoments
