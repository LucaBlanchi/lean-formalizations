module

public import Matrices.PrescribedOrbital

@[expose] public section
namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
open scoped ENNReal
noncomputable section

theorem Orbital.real (a : ℕ) (α : ℝ) :
    Orbital (X-C α) a (realCentral (Fin a) α) (realGLHaar (Fin a)) := by
  refine ⟨monic_X_sub_C _,by simp,by simp,realRoot_charpoly a α,realRoot_annihilated a α,?_⟩
  intro _ n _ T _
  apply Central.bound_mono (realCentral_bound _ _ _)
  simpa [cost,archFactor,archPower,discr_of_degree_eq_one (degree_X_sub_C α)] using cap_one n

theorem quadratic_monic (α β : ℝ) : (quadratic α β).Monic := by
  apply Monic.add_of_left ((monic_X_sub_C _).pow _)
  exact degree_C_le.trans_lt (by simp [degree_pow])

theorem Orbital.complex (a : ℕ) (α β : ℝ) (hb : β ≠ 0) :
    Orbital (quadratic α β) a (complexCentral a α β) (complexGLHaar a) := by
  have hd : (quadratic α β).natDegree = 2 := natDegree_eq_of_degree_eq_some
    (quadratic_degree α β)
  refine ⟨quadratic_monic _ _,by rw [hd];decide,by simp [Dbl,hd,mul_two],
    complexRoot_charpoly a α β,complexRoot_annihilated a α β,?_⟩
  intro _ n hn T ht
  apply Central.bound_mono (complexCentral_bound a α β T hb)
  have he : 2*(T/|β|) = 2*2*(T * (2*|β|)⁻¹) := by field_simp
  have hc : ((2*a).factorial:ℝ≥0∞) * 2^(a*a) * 2^(a*a) ≤ cost n 2 := by
    have h : 2*a ≤ n := by simpa [Dbl,two_mul] using hn
    have ha : a ≤ n := by omega
    refine le_trans ?_ (show cap n ≤ cost n 2 from
      le_self_pow₀ (cap_one _) (by decide : 2*2-1≠0))
    unfold cap
    refine le_trans ?_ (le_mul_of_one_le_right zero_le ?_)
    · gcongr <;> norm_num
    · exact one_le_pow₀ (one_le_pow₀ le_add_self)
  rw [archFactor,archPower,hd,quadratic_discr,he,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul ht.le,ENNReal.ofReal_ofNat,
    mul_pow,mul_pow,mul_pow,show Nat.choose 2 2=1 by decide,mul_one,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ (2*|β|)⁻¹),inv_pow,← sq a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc zero_le)
  rw [sq a]
  exact le_of_eq (by ac_rfl)

end
end Matrices.Prescribed
