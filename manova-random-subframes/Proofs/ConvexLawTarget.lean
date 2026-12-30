module

public import Proofs.ConvexLawForms
public import Proofs.LawIntegral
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

open MeasureTheory

def reference (γ p : ℝ) (f : ℝ → ℝ) :=
  (1-p)*f 0+p*sigmaLaw γ p (fun x => f (x/γ))

variable (hi : Interior γ p)
include hi

theorem ref_nonneg (hf : ∀ x ∈ Set.Icc (0:ℝ) γ⁻¹, 0 ≤ f x) :
    0 ≤ reference γ p f := by
  have hp := hi.hp
  have hq := sub_pos.mpr hi.hq
  have hg := hi.hg
  have hh (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ f (x/γ) :=
    hf _ ⟨div_nonneg hx.1 hg.le,by rw [div_eq_mul_inv];exact mul_le_of_le_one_left (by positivity) hx.2⟩
  have hb : 0 ≤ ∫ x in bulk γ p, weight γ p x*f (x/γ) := by
    refine setIntegral_nonneg measurableSet_Ioo (fun x hx => mul_nonneg ?_
      (hh x ⟨(hi.bounds hx).1.le,(hi.bounds hx).2.le⟩))
    obtain ⟨hx0,hx1⟩ := hi.bounds hx
    unfold weight arc
    have := sub_pos.mpr hx1
    positivity
  have h0 := hf 0 ⟨le_rfl,by positivity⟩
  have h1 := hh 1 ⟨zero_le_one,le_rfl⟩
  unfold reference sigmaLaw
  simp only [zero_div]
  positivity

theorem ref_const (c : ℝ) : reference γ p (fun _ => c) = c := by
  have ht := Interior.sigma_mul γ p c (fun _ => 1)
  simp only [mul_one,hi.sigma_one] at ht
  rw [reference,ht]
  ring

theorem ref_form (hm : γ⁻¹ ≤ M) : Form M 1 (reference γ p) := by
  have hg := hi.hg
  have hc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0:ℝ) M)) :
      ContinuousOn (fun x => f (x/γ)) (Set.Icc (0:ℝ) 1) :=
    hf.comp (continuousOn_id.div_const γ)
      fun x hx => ⟨div_nonneg hx.1 hg.le,by
        change x/γ ≤ M
        rw [div_eq_mul_inv]
        exact (mul_le_of_le_one_left (by positivity) hx.2).trans hm⟩
  have hs {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0:ℝ) M))
      (hg : ContinuousOn g (Set.Icc (0:ℝ) M)) :
      reference γ p (fun x => f x-g x) = reference γ p f-reference γ p g := by
    rw [reference,reference,reference,hi.sigma_sub (hc hf) (hc hg)]
    ring
  refine ⟨fun hf hg => hs hf hg,?_,?_⟩
  · intro c f
    rw [reference,reference,Interior.sigma_mul γ p c (fun x => f (x/γ))]
    ring
  intro f ε hf _ hh
  have h1 := ref_nonneg hi (f:=fun x => ε-f x) fun x hx =>
    sub_nonneg.mpr (abs_le.mp (hh x ⟨hx.1,hx.2.trans hm⟩)).2
  have h2 := ref_nonneg hi (f:=fun x => f x- -ε) fun x hx =>
    sub_nonneg.mpr (abs_le.mp (hh x ⟨hx.1,hx.2.trans hm⟩)).1
  rw [hs continuousOn_const hf,ref_const hi] at h1
  rw [hs hf continuousOn_const,ref_const hi] at h2
  rw [one_mul]
  exact abs_le.mpr ⟨sub_nonneg.mp h2,sub_nonneg.mp h1⟩

theorem ref_kernel {e : ℝ} (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    reference γ p (kernel ρ) = 1-p*e := by
  unfold reference kernel
  rw [hi.sigma_error hr hb]
  simp
  ring

end ConvexLaw

end ManovaMoments
