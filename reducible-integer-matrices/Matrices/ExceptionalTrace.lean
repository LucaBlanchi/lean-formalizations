module

public import Mathlib.RingTheory.Trace.Basic
public import Matrices.ExceptionalNewton
public import Matrices.ExceptionalTraceIdeal
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace Matrices

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

theorem exceptional_trace_sum (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : E) = ∑ σ : K →ₐ[ℚ] E, σ (x:K) := by
  rw [← trace_eq_sum_embeddings E, ← Algebra.coe_trace_int]
  simp

private lemma exceptional_dvd_descent {E : Type*} [Field E] [CharZero E]
    (σ : K →ₐ[ℚ] E) (x : 𝓞 K) {p : ℤ} (hp : p ≠ 0)
    (h : (p : integralClosure ℤ E) ∣ ⟨σ (x:K), map_isIntegral_int σ x.2⟩) :
    (p : 𝓞 K) ∣ x := by
  obtain ⟨z,hz⟩ := h
  have he : σ (x:K) = (p:E) * (z:E) := by
    exact congrArg (fun u : integralClosure ℤ E => (u:E)) hz |>.trans
      (by simp)
  have hi : IsIntegral ℤ ((x:K) / p) := by
    apply (isIntegral_algHom_iff (σ.restrictScalars ℤ) σ.injective).mp
    change IsIntegral ℤ (σ ((x:K) / p))
    rw [map_div₀, map_intCast, he, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hp)]
    exact z.2
  refine ⟨⟨_,hi⟩, RingOfIntegers.ext ?_⟩
  change (x:K) = ((p : 𝓞 K) : K) * ((x:K) / p)
  simp
  field_simp [show (p:K) ≠ 0 from Int.cast_ne_zero.mpr hp]

theorem exceptional_trace_power (x : 𝓞 K) {p : ℤ} (hp : p ≠ 0)
    (h : x ∈ exceptionalTraceIdeal (𝓞 K) (p * (finrank ℚ K).factorial)) :
    (p : 𝓞 K) ∣ x ^ finrank ℚ K := by
  let E := AlgebraicClosure K
  let a (σ : K →ₐ[ℚ] E) : integralClosure ℤ E := ⟨σ (x:K), map_isIntegral_int σ x.2⟩
  have hh (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ Fintype.card (K →ₐ[ℚ] E)) :
      (p : integralClosure ℤ E) * (Fintype.card (K →ₐ[ℚ] E)).factorial ∣
        ∑ σ, a σ ^ i := by
    rw [AlgHom.card]
    have ht := h (x^(i-1))
    rw [← pow_succ', Nat.sub_add_cancel hi] at ht
    obtain ⟨c,hc⟩ := ht
    refine ⟨(c : integralClosure ℤ E), Subtype.ext ?_⟩
    have hu := exceptional_trace_sum E (x^i)
    rw [hc, Int.cast_mul, Int.cast_mul, Int.cast_natCast] at hu
    simpa [a] using! hu.symm
  let j : K →ₐ[ℚ] E := IsScalarTower.toAlgHom ℚ K E
  have ha := exceptional_power_dvd a hh j
  rw [AlgHom.card] at ha
  apply exceptional_dvd_descent j _ hp
  have he : (⟨j ((x ^ finrank ℚ K : 𝓞 K):K),
      map_isIntegral_int j (x^finrank ℚ K : 𝓞 K).2⟩ : integralClosure ℤ E) =
      a j ^ finrank ℚ K := by
    apply Subtype.ext
    simp [a]
  exact dvd_trans ha (dvd_of_eq he.symm)

theorem exceptional_trace_divisible (x : 𝓞 K) {p : ℤ} (hp : p ≠ 0)
    (h : ∀ y : 𝓞 K, p^2 * (finrank ℚ K).factorial ∣ Algebra.trace ℤ _ (x*y)) :
    (p : 𝓞 K) ∣ x := by
  rw [pow_two, mul_assoc] at h
  exact exceptional_trace_descent hp
    (fun z hz => ⟨_,exceptional_trace_power z hp hz⟩) x h

end Matrices
