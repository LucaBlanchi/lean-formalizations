module

public import Matrices.AdelicAdditivePrimitive

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def additivePivotChoice (x y : AdeleRing (𝓞 K) K) : IntegralAdeles K :=
  fun v => if Valued.v (x.2 v) < 1 ∧ Valued.v (y.2 v) = 1 then 1 else 0

def additivePivotCoeff (x y : AdeleRing (𝓞 K) K) : AdeleRing (𝓞 K) K :=
  (0,additiveIntegralMap (𝓞 K) K (additivePivotChoice x y))

theorem additivePivot_unit (x y : AdeleRing (𝓞 K) K)
    (hi : ∀ v, x.1 v ≠ 0) (hf : ∀ v, x.2 v ≠ 0)
    (hp : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ¬ (x ∈ additiveSmall v ∧ y ∈ additiveSmall v)) :
    IsUnit (x + additivePivotCoeff x y * y) := by
  let z := x + additivePivotCoeff x y * y
  have he (v : HeightOneSpectrum (𝓞 K)) : z.2 v =
      (x.2 v + (if Valued.v (x.2 v) < 1 ∧ Valued.v (y.2 v) = 1 then 1 else 0) * y.2 v) := by
    change x.2 v + (additivePivotChoice x y v).val * y.2 v = _
    simp only [additivePivotChoice];split <;> rfl
  have hh (v : HeightOneSpectrum (𝓞 K)) (h : Valued.v (x.2 v) < 1 ∧ Valued.v (y.2 v) = 1) :
      Valued.v (z.2 v) = 1 := by
    rw [he,ite_eq_left h,one_mul,Valuation.map_add_eq_of_lt_right _ (h.1.trans_eq h.2.symm),h.2]
  have hz (v : HeightOneSpectrum (𝓞 K)) : z.2 v ≠ 0 := by
    by_cases h : Valued.v (x.2 v) < 1 ∧ Valued.v (y.2 v) = 1
    · intro h0
      have hv := hh v h
      rw [h0,map_zero] at hv
      exact zero_ne_one hv
    · rw [he,ite_eq_right h,zero_mul,add_zero]
      exact hf v
  have ht : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, (z.2 v)⁻¹ ∈ v.adicCompletionIntegers K := by
    filter_upwards [hp,x.2.property,y.2.property] with v hv hx hy
    change Valued.v (x.2 v) ≤ 1 at hx
    change Valued.v (y.2 v) ≤ 1 at hy
    have hu : Valued.v (z.2 v) = 1 := by
      rcases hx.eq_or_lt with h|h
      · rw [he,ite_eq_right (fun p => h.not_lt p.1),zero_mul,add_zero,h]
      · exact hh v ⟨h,hy.eq_or_lt.resolve_right (fun k => hv ⟨h,k⟩)⟩
    change Valued.v ((z.2 v)⁻¹) ≤ 1
    rw [map_inv₀,hu,inv_one]
  let w : AdeleRing (𝓞 K) K := (fun v => (x.1 v)⁻¹,⟨fun v => (z.2 v)⁻¹,ht⟩)
  have heq : z*w=1 := by
    apply Prod.ext
    · funext v
      change (x.1 v + 0 * y.1 v) * (x.1 v)⁻¹ = 1
      simp [hi v]
    · ext v : 1
      exact mul_inv_cancel₀ (hz v)
  exact ⟨⟨z,w,heq,by rwa [mul_comm]⟩,rfl⟩

end
end Matrices
