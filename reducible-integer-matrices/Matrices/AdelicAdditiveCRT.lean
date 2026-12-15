module

public import Matrices.AdelicIntegralCompact
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace Matrices
open IsDedekindDomain NumberField WithZero
noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

private theorem additive_clear (v : HeightOneSpectrum R) (a : K)
    {t : R} (ht : t ∈ v.asIdeal ^ (log (v.valuation K a)).natAbs) :
    v.valuation K (a * algebraMap R K t) ≤ 1 := by
  rw [map_mul,v.valuation_of_algebraMap]
  have h := (v.intValuation_le_pow_iff_mem _ _).mpr ht
  rw [Int.natCast_natAbs,exp_neg] at h
  exact (mul_le_mul_of_nonneg_left h zero_le).trans (mul_inv_le_one_of_le₀
    (le_exp_log.trans (by simp [le_abs_self])) zero_le)

/-- Preserve one local principal part, clearing every other denominator. -/
theorem additive_principal_part (v : HeightOneSpectrum R) (a : K) :
    ∃ b : K, v.valuation K (a-b) ≤ 1 ∧
      ∀ w : HeightOneSpectrum R, w ≠ v → w.valuation K b ≤ 1 := by
  classical
  let I (w : HeightOneSpectrum R) := w.asIdeal ^ (log (w.valuation K a)).natAbs
  let S := (HeightOneSpectrum.Support.finite R a).toFinset.erase v
  have hc : ∀ w ∈ S, IsCoprime (I v) (I w) :=
    fun w hw => v.isCoprime_pow_of_ne w (Finset.mem_erase.mp hw).1.symm _ _
  obtain ⟨r,hr,t,ht,h⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_biInf hc)
  have he : ∀ w ∈ S, t ∈ I w := by simpa using ht
  refine ⟨a * algebraMap R K t,?_,?_⟩
  · rw [show a - a * algebraMap R K t = a * algebraMap R K r by
      rw [eq_sub_of_add_eq h,map_sub,map_one,mul_sub,mul_one]]
    exact additive_clear v a hr
  · intro w hw
    by_cases hs : 1 < w.valuation K a
    · exact additive_clear w a (he w (Finset.mem_erase.mpr ⟨hw,
        (Set.Finite.mem_toFinset _).mpr hs⟩))
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left (w.valuation_le_one (K:=K) t) zero_le).trans
        (by rw [mul_one];exact not_lt.mp hs)

end
end Matrices
