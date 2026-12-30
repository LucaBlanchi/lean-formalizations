module

public import Proofs.SamplingExponential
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

def Local (S : Finset ι) (X : Bits ι → ℝ) :=
  ∀ b c, (∀ i ∈ S, b i = c i) → X b = X c

omit [Fintype ι] in
theorem average_local {S : Finset ι} {i : ι} (h : Local (insert i S) X) :
    Local S (averageOut p i X) := by
  intro b c he
  have hh (v : Bool) : X (update b i v) = X (update c i v) := by
    refine h _ _ fun j hj => ?_
    by_cases hji : j=i
    · simp [hji]
    rw [update_of_ne hji,update_of_ne hji]
    exact he _ (mem_of_mem_insert_of_ne hj hji)
  rw [averageOut,averageOut,hh,hh]

theorem mgf_local (hp : Density p) (S : Finset ι) (h : Local S X) (hX : LipschitzBits K X)
    (ht : |t| * K ≤ 1) :
    E p (fun b => exp (t*X b)) ≤ exp (S.card*(t*K)^2+t*E p X) := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    have he : X = fun _ => X (fun _ => false) := by
      funext b
      exact h _ _ (by simp)
    rw [he,E_const,E_const]
    simp
  | @insert i S hi ih =>
    have hh := ih (average_local (p:=p) h) (average_lipschitz hp hX i)
    rw [show E p (averageOut p i X) = E p X from E_smooth ..] at hh
    have hu := E_mono hp (g:=fun b => exp ((t*K)^2)*exp (t*averageOut p i X b))
      (fun b => exp_scalar hp (hX b i) ht)
    rw [E_smooth p i (fun b => exp (t*X b)),E_mul] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_)
    rw [←exp_add,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    congr 1
    ring

theorem mgf (hp : Density p) (hX : LipschitzBits K X) (ht : |t| * K ≤ 1) :
    E p (fun b => exp (t*(X b-E p X))) ≤ exp (Fintype.card ι*(t*K)^2) := by
  have hh := mgf_local hp univ (X:=X)
    (fun b c h => congrArg X (funext fun i => h i (mem_univ i))) hX ht
  simp_rw [mul_sub,sub_eq_neg_add,exp_add]
  rw [E_mul]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [←exp_add,card_univ]
  congr 1
  ring

end Sampling

end ManovaMoments
