module

public import Proofs.MixedLog
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

def affineMajor (A C m t z : ℝ) :=
  (1+t*z)*(Real.log (A+t*m*C)+(z-t*m)*(C/(A+t*m*C)))

theorem affine_major_mean {m : ℝ} {Z : ℝ≥0 → ℝ} (hi : Integrable Z μ)
    (hi2 : Integrable (fun x => Z x^2) μ) (hc : ∫ t, Z t ∂μ = 0)
    (hm : ∫ t, Z t^2 ∂μ = m) (A C t : ℝ) :
    Integrable (fun x => affineMajor A C m t (Z x)) μ ∧
    (∫ x, affineMajor A C m t (Z x) ∂μ) = Real.log (A+t*m*C) := by
  let L := Real.log (A+t*m*C)
  let c := C/(A+t*m*C)
  let B := t*L+(1-t^2*m)*c
  have he (x) : affineMajor A C m t (Z x) =
      L+B*Z x+t*c*(Z x^2-m) := by unfold affineMajor B L c;ring
  have hi' : Integrable (fun x => L+B*Z x) μ := (integrable_const L).add (hi.const_mul B)
  have hi'' : Integrable (fun x => Z x^2-m) μ := hi2.sub (integrable_const m)
  simp_rw [he]
  refine ⟨hi'.add (hi''.const_mul _),?_⟩
  rw [integral_add hi' (hi''.const_mul _),integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hi2 (integrable_const _),hc,hm]
  simp [L]

theorem affine_tangent {A C m t z : ℝ} (h1 : 0 < A+t*m*C)
    (h2 : 0 < A+z*C) (h3 : 0 ≤ 1+t*z) :
    (1+t*z)*Real.log (A+z*C) ≤ affineMajor A C m t z := by
  have hl := power_log_tangent h2 h1
  rw [show (A+z*C-(A+t*m*C))/(A+t*m*C)=(z-t*m)*(C/(A+t*m*C)) by ring] at hl
  exact mul_le_mul_of_nonneg_left (by linarith) h3

theorem lower_chord {m d : ℝ} {Z : ℝ≥0 → ℝ} (hi : Integrable Z μ)
    (hi2 : Integrable (fun x => Z x^2) μ) (hc : ∫ t, Z t ∂μ = 0)
    (hm : ∫ t, Z t^2 ∂μ = m) (hd : ∀ x, |d*Z x| ≤ 1)
    {a c : ℝ≥0} (ha : Z a = -d*m) (hc' : Z c = d*m)
    {A C : ℝ} (f : ℝ≥0 → ℝ) (hf : ∀ x, 0 < f x) (he : ∀ x, f x = A+Z x*C) :
    0 ≤ ∫ x, -Real.log (f x) - ((1/2)* -Real.log (f c)+(1-1/2)* -Real.log (f a)) ∂μ := by
  let g (x) := -Real.log (f x) - ((1/2)* -Real.log (f c)+(1-1/2)* -Real.log (f a))
  by_cases hg : Integrable g μ
  · have h1 := affine_major_mean hi hi2 hc hm A C d
    have h2 := affine_major_mean hi hi2 hc hm A C (-d)
    let L := Real.log (A+d*m*C)+Real.log (A+ -d*m*C)
    let u (x) := affineMajor A C m d (Z x) + affineMajor A C m (-d) (Z x)
    have hu : Integrable u μ := h1.1.add h2.1
    have hue : (∫ x, u x ∂μ) = L := by
      unfold u;rw [integral_add h1.1 h2.1,h1.2,h2.2]
    have hh : (∫ x, (L-u x)/2 ∂μ) = 0 := by
      rw [integral_div,integral_sub (integrable_const _) hu,hue];simp
    apply le_trans hh.ge
    apply integral_mono (Integrable.div_const ((integrable_const _).sub hu) 2) hg
    intro x
    have hv (y) : 0 < A+Z y*C := (hf y).trans_eq (he y)
    have hl := affine_tangent (show 0 < A+d*m*C by rw [←hc'];exact hv c)
      (hv x) (by linarith [(abs_le.mp (hd x)).1])
    have hr := affine_tangent (show 0 < A+ -d*m*C by rw [←ha];exact hv a)
      (hv x) (by linarith [(abs_le.mp (hd x)).2])
    change (L-u x)/2 ≤ g x
    unfold L u g
    rw [he,he,he,ha,hc']
    linarith only [hl,hr]
  exact (integral_undef hg).ge

end ManovaMoments
