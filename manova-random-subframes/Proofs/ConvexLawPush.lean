module

public import Proofs.ConvexLawKernelLimit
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
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

def unitize (x : ℝ) := x/(1+x)

theorem unitize_range (x : ℝ) (hx : 0 ≤ x) : unitize x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg hx (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

theorem unitize_kernel (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : 0 ≤ x) :
    kernel t (unitize x) = (1-(-t)*kernel (1+t) x)/(1+t) := by
  unfold kernel unitize
  field_simp
  ring

variable [Nonempty ι] {m : Option ℕ}

omit [DecidableEq κ] in
theorem push_form (hv : Valid (Fintype.card ι) p m) (F : Matrix κ ι ℂ) :
    Form 1 1 (fun f => obs p m F (fun x => f (unitize x))) := by
  refine ⟨fun _ _ => obs_sub ..,fun _ _ => obs_mul ..,?_⟩
  intro f ε _ _ hf
  rw [one_mul]
  apply hv.bound
  intro b
  rw [sampleTest,test]
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact (sum_le_sum (s:=univ) (fun i _ =>
    hf _ (unitize_range _ ((subgram_psd F b).eigenvalues_nonneg i)))).trans (by simp)

theorem ref_push_form (hi : Interior γ p) :
    Form 1 1 (fun f => reference γ p (fun x => f (unitize x))) := by
  have hc : ContinuousOn unitize (Set.Icc (0:ℝ) γ⁻¹) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun x hx => by dsimp;have := hx.1;positivity)
  have ht {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0:ℝ) 1)) :
      ContinuousOn (fun x => f (unitize x)) (Set.Icc (0:ℝ) γ⁻¹) :=
    hf.comp hc (fun _ hx => unitize_range _ hx.1)
  have hr := ref_form hi le_rfl
  refine ⟨fun hf hg => hr.sub (ht hf) (ht hg),fun _ _ => hr.mul ..,?_⟩
  intro f ε hf he hk
  exact hr.bound (ht hf) he (fun x hx => hk _ (unitize_range _ hx.1))

omit [DecidableEq κ] [Nonempty ι] in
theorem obs_congr (p : ℝ) (m : Option ℕ) (F : Matrix κ ι ℂ)
    (hh : ∀ x : ℝ, 0 ≤ x → f x = g x) :
    obs p m F f = obs p m F g := by
  unfold obs
  congr 1
  funext b
  exact sum_congr rfl fun i _ => hh _ ((subgram_psd F b).eigenvalues_nonneg i)

theorem ref_congr (hi : Interior γ p) (hh : ∀ x ∈ Set.Icc (0:ℝ) γ⁻¹, f x = g x) :
    reference γ p f = reference γ p g := by
  have hg := hi.hg
  rw [reference,reference,hh 0 ⟨le_rfl,by positivity⟩]
  congr 2
  exact hi.sigma_congr fun x hx => hh _ ⟨div_nonneg hx.1 hg.le,by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hx.2⟩

end ConvexLaw

end ManovaMoments
