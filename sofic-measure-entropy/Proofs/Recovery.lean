module

public import Proofs.Diagonal

@[expose] public noncomputable section

namespace SoficEntropy

open Classical MeasureTheory Filter
open scoped ENNReal

variable {C Ω : Type} [MeasurableSpace C] [MeasurableSpace Ω]

/-- Rigidity of the limiting coupling, §5.2. The two coefficients of the
diffuse product terms need not even be equal. -/
theorem rigidity (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableEq C]
    (p : C → ℝ) (hp : Measurable p) (hinj : Function.Injective p)
    (h0 : ∀ c, 0 ≤ p c) (h1 : ∀ c, p c ≤ 1) (X Y : Ω → C)
    (hx : Measurable X) (hy : Measurable Y) (hs : μ.map X = μ.map Y)
    [NullSingletonClass (μ.map X)] (a b : ℝ≥0∞)
    (he : endpoints (μ.map X) (markedLaw μ p X X) a =
      endpoints (μ.map X) (markedLaw μ p X Y) b) : X =ᵐ[μ] Y := by
  have hm : markedLaw μ p X X = markedLaw μ p X Y := by
    ext1 E hE
    rw [← diagonal_mass (μ.map X) _ a hE,← diagonal_mass (μ.map X) (markedLaw μ p X Y) b hE,he]
  have hl : ∫ t, p (X t) * p (X t) ∂μ = ∫ t, p (X t) * p (Y t) ∂μ := by
    rw [← cross μ p hp h0 hx hx,← cross μ p hp h0 hx hy,hm]
  have hr : ∫ t, p (X t) * p (X t) ∂μ = ∫ t, p (Y t) * p (Y t) ∂μ := by
    rw [← integral_map (f:=fun c => p c * p c) hx.aemeasurable (hp.mul hp).aestronglyMeasurable,
      ← integral_map (f:=fun c => p c * p c) hy.aemeasurable (hp.mul hp).aestronglyMeasurable,hs]
  have hi {A B : Ω → C} (ha : Measurable A) (hb : Measurable B) :
      Integrable (fun t => p (A t) * p (B t)) μ := by
    apply Integrable.of_bound ((hp.comp ha).mul (hp.comp hb)).aestronglyMeasurable 1
    refine Eventually.of_forall fun t => ?_
    change ‖p (A t) * p (B t)‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (h0 _))]
    exact (mul_le_mul (h1 _) (h1 _) (h0 _) zero_le_one).trans (one_mul _).le
  let f := fun t => p (X t)*p (X t) + p (Y t)*p (Y t) - (p (X t)*p (Y t) + p (X t)*p (Y t))
  have hf : 0 ≤ f := fun t => by
    dsimp [f]
    nlinarith [sq_nonneg (p (X t)-p (Y t))]
  have hf' : Integrable f μ := ((hi hx hx).add (hi hy hy)).sub ((hi hx hy).add (hi hx hy))
  have hz : ∫ t, f t ∂μ = 0 := by
    dsimp [f]
    refine Eq.trans (integral_sub ((hi hx hx).add (hi hy hy)) ((hi hx hy).add (hi hx hy))) ?_
    change (∫ t, p (X t)*p (X t) + p (Y t)*p (Y t) ∂μ) -
      (∫ t, p (X t)*p (Y t) + p (X t)*p (Y t) ∂μ) = 0
    rw [
      integral_add (hi hx hx) (hi hy hy),integral_add (hi hx hy) (hi hx hy),← hr,hl,sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf hf').mp hz] with t ht
  apply hinj
  change p (X t)*p (X t) + p (Y t)*p (Y t) - (p (X t)*p (Y t) + p (X t)*p (Y t)) = 0 at ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : (p (X t)-p (Y t))^2 = 0))

end SoficEntropy
