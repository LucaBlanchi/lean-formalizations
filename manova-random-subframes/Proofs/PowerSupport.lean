module

public import Proofs.PowerEnvelope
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

theorem response_support {r y : ℝ} (hr : 0 < r)
    (hy : ∫ x, response r x ∂μ = 1-y) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∫ x, B*(t*response t x-r*(1-y))-C*((1-response t x)-y) ∂μ := by
  let R := response r
  let A := ∫ x, R x^2 ∂μ
  let B := ∫ x, R x-R x^2 ∂μ
  have hh (x) : 0 < R x ∧ R x ≤ 1 := response_bounds hr.le x
  have hi : Integrable R μ := response_integrable hr.le
  have hi' : Integrable (fun x => R x^2) μ := by
    refine Integrable.of_bound (hi.aestronglyMeasurable.pow _) 1 ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hh x).1.le (hh x).2
  have ha : 0 < A := by
    refine (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi').mpr ?_
    have he : Function.support (fun x => R x^2) = Set.univ :=
      Set.eq_univ_of_forall fun x => (pow_pos (hh x).1 2).ne'
    rw [he,measure_univ];exact zero_lt_one
  have hb : 0 ≤ B := integral_nonneg fun x => sub_nonneg.mpr (by nlinarith [(hh x).1,(hh x).2])
  refine ⟨B,r*A,hb,mul_pos hr ha,fun t ht => ?_⟩
  let z := (t-r)*(r*(A+B)/(r*A+t*B))
  let P (x) := B*R x^2-A*(R x-R x^2)
  have hi'' : Integrable (fun x => R x-R x^2) μ := hi.sub hi'
  have hip : Integrable P μ := (hi'.const_mul B).sub (hi''.const_mul A)
  have hp : (∫ x, P x ∂μ) = 0 := by
    unfold P
    rw [integral_sub (hi'.const_mul B) (hi''.const_mul A),integral_const_mul,integral_const_mul]
    change B*A-A*B=0
    ring
  let L (x) := z*P x+(B*r+r*A)*(R x-(1-y))
  have hh' : Integrable (fun x => R x-(1-y)) μ := hi.sub (integrable_const _)
  have hL : Integrable L μ := (hip.const_mul z).add (hh'.const_mul _)
  have hl : (∫ x, L x ∂μ) = 0 := by
    unfold L
    rw [integral_add (hip.const_mul z) (hh'.const_mul _),integral_const_mul,hp,integral_const_mul,
      integral_sub hi (integrable_const _),integral_const]
    simp [R,hy]
  have hiT := response_integrable (μ:=μ) ht
  have hiY : Integrable (fun x => B*(t*response t x-r*(1-y))-r*A*((1-response t x)-y)) μ :=
    (((hiT.const_mul t).sub (integrable_const _)).const_mul B).sub
      ((((integrable_const _).sub hiT).sub (integrable_const _)).const_mul _)
  apply le_trans hl.ge (integral_mono hL hiY ?_)
  intro x
  dsimp only [L,P,z,R]
  linarith only [response_quadratic hr ht ha hb x]

end ManovaMoments
