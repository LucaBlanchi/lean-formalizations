module

public import Proofs.ConvexLawMean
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

def Supports (F : Matrix κ ι ℂ) (M : ℝ) :=
  ∀ b i, (subgram_psd F b).isHermitian.eigenvalues i ≤ M

structure Form (M K : ℝ) (X : (ℝ → ℝ) → ℝ) : Prop where
  sub : ∀ {f g}, ContinuousOn f (Set.Icc (0:ℝ) M) → ContinuousOn g (Set.Icc (0:ℝ) M) →
    X (fun x => f x-g x) = X f-X g
  mul : ∀ (c : ℝ) f, X (fun x => c*f x) = c*X f
  bound : ∀ {f ε}, ContinuousOn f (Set.Icc (0:ℝ) M) → 0 ≤ ε →
    (∀ x ∈ Set.Icc (0:ℝ) M, |f x| ≤ ε) → |X f| ≤ K*ε

variable {m : Option ℕ} {V : Matrix κ ι ℂ}

omit [DecidableEq κ] in
theorem obs_sub (p : ℝ) (m : Option ℕ) (F : Matrix κ ι ℂ) (f g : ℝ → ℝ) :
    obs p m F (fun x => f x-g x) = obs p m F f-obs p m F g := by
  simp only [obs,sampleTest,test,sum_sub_distrib,mean_sub]

omit [DecidableEq κ] in
theorem obs_mul (p : ℝ) (m : Option ℕ) (F : Matrix κ ι ℂ) (c : ℝ) (f : ℝ → ℝ) :
    obs p m F (fun x => c*f x) = c*obs p m F f := by
  simp only [obs,sampleTest,test,←Finset.mul_sum,mean_mul]

variable [Nonempty ι] (hv : Valid (Fintype.card ι) p m)
include hv

omit [DecidableEq κ] in
theorem Valid.form (hs : Supports V M) : Form M 1 (obs p m V) := by
  refine ⟨fun _ _ => obs_sub ..,obs_mul _ _ _,?_⟩
  intro f ε _ _ hf
  rw [one_mul]
  apply hv.bound
  intro b
  rw [sampleTest,test]
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact (sum_le_sum (s:=univ) (fun i _ =>
    hf _ ⟨(subgram_psd V b).eigenvalues_nonneg i,hs b i⟩)).trans (by simp)

theorem Valid.response_form [Nonempty κ] (hV : V*Vᴴ=1) (hg : 0 < γ) (hm : γ⁻¹ ≤ M)
    {d : κ → ℝ} (hd : ∀ i, |d i| ≤ K) : Form M K (response p m γ V d) := by
  constructor
  · intro f g _ _
    simp only [response,score,←spec_sub,Matrix.sub_mul,rt_sub,mean_sub]
  · intro c f
    simp only [response,score,←spec_smul,Matrix.smul_mul,rt_smul,mean_mul]
  intro f ε _ he hf
  apply hv.bound
  intro b
  have hh := spec_norm (subgram_psd (base γ V) b) he
    (f:=f) (fun i => hf _ ⟨(subgram_psd _ _).eigenvalues_nonneg i,(base_bound hV hg b i).trans hm⟩)
  apply (rt_bound _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm K]
  exact (norm_mul_le ..).trans (mul_le_mul hh (direction_norm hV b _ hd) (norm_nonneg _) he)

end ConvexLaw

end ManovaMoments
