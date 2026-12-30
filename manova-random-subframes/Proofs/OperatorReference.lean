module

public import Proofs.OperatorRational
public import Proofs.ConvexLawTarget
public import Proofs.ConvexLawFirst
public import Proofs.ConvexLawPull
public import Proofs.ConvexLawPush
public import Proofs.LawSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}
open ConvexLaw
variable {γ p ρ ε : ℝ} {m : Option ℕ} {g : ℝ → ℝ}

open PowerSeries in
theorem first_mean (hi : Interior γ p) : sigmaLaw γ p id = γ := by
  have hh := congrArg (coeff 1) hi.sigma_quad
  simp [coeff_one_mul,hi.sigma_one,coeff_one,constantCoeff_mk] at hh
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast hi.hp.ne'
  exact_mod_cast mul_left_cancel₀ hp (hh.trans (mul_comm _ _))

theorem ref_id (hi : Interior γ p) : reference γ p id = p := by
  have hh := Interior.sigma_mul γ p γ⁻¹ id
  rw [first_mean hi,inv_mul_cancel₀ hi.hg.ne'] at hh
  rw [reference]
  simp only [id_eq,div_eq_inv_mul] at hh ⊢
  rw [hh];ring

theorem Simple.cont (hf : Simple f) : ContinuousOn f (Set.Ici 0) := by
  induction hf with
  | affine => fun_prop
  | @kernel c ρ hc hr =>
    intro x hx
    have := (show 0 ≤ x from hx)
    apply ContinuousAt.continuousWithinAt
    unfold ConvexLaw.kernel;fun_prop (disch := positivity)
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ he h1 => exact h1.congr (fun t ht => (he t ht).symm)

theorem ref_eq (hi : Interior γ p) (h : ∀ t, 0 ≤ t → f t = g t) :
    reference γ p f = reference γ p g := by
  rw [reference,reference,h _ le_rfl]
  congr 2
  exact hi.sigma_congr fun t ht => h _ (div_nonneg ht.1 hi.hg.le)

theorem ref_add (hi : Interior γ p) (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ici 0)) :
    reference γ p (fun x => f x+g x) = reference γ p f+reference γ p g := by
  have hh := ref_form hi le_rfl
  have he := hh.sub (g:=fun t => (-1:ℝ)*g t) (hf.mono Set.Icc_subset_Ici_self)
    ((continuousOn_const (c:=(-1:ℝ))).mul (hg.mono Set.Icc_subset_Ici_self))
  rw [hh.mul] at he
  simpa using he

omit [DecidableEq J] in
theorem obs_add (p : ℝ) (m : Option ℕ) (F : Matrix J ι ℂ) (f g : ℝ → ℝ) :
    obs p m F (fun x => f x+g x) = obs p m F f+obs p m F g := by
  simp only [obs,sampleTest,test,sum_add_distrib,ConvexLaw.mean_add]

end Operator

end ManovaMoments
