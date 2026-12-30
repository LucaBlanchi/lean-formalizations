module

public import Proofs.OperatorReference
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


theorem affine_eq (a b : ℝ) :
    (fun t => a+t*b) = (fun t => a+b*id t) := by
  funext t; simp [mul_comm]

theorem ref_affine (hi : Interior γ p) (a b : ℝ) :
    reference γ p (fun t => a+t*b) = a+p*b := by
  have hh := ref_form hi le_rfl
  rw [affine_eq,ref_add hi (f:=fun _ => a) (g:=fun t => b*id t)
    continuousOn_const (by fun_prop),ref_const hi,hh.mul b id,ref_id hi,mul_comm b]

omit [DecidableEq J] in
theorem obs_affine [Nonempty ι] (hv : Valid (Fintype.card ι) p m)
    (F : Matrix J ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι) (a b : ℝ) :
    obs p m F (fun t => a+t*b) = a+p*b := by
  have hh := obs_mul p m F a (fun _ => 1)
  simp only [mul_one,hv.obs_one F] at hh
  rw [affine_eq,obs_add p m F (fun _ => a) (fun t => b*id t),hh,
    obs_mul _ _ _ b id,hv.obs_id F he,mul_comm b]

theorem ref_lower (hi : Interior γ p) (hf : ContinuousOn f (Set.Ici 0)) (hg : Simple g)
    (h : ∀ t ∈ Set.Icc (0:ℝ) γ⁻¹, f t-ε ≤ g t) :
    reference γ p f-ε ≤ reference γ p g := by
  have hh := ref_form hi le_rfl
  have he := ref_nonneg hi (f:=fun t => g t - (f t-ε)) (fun t ht => sub_nonneg.mpr (h t ht))
  have hs := hf.mono (show Set.Icc (0:ℝ) γ⁻¹ ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self)
  rw [hh.sub (g:=fun t => f t-ε) (hg.cont.mono Set.Icc_subset_Ici_self) (hs.sub continuousOn_const),
    hh.sub hs continuousOn_const,ref_const hi] at he
  exact sub_nonneg.mp he

end Operator

end ManovaMoments
