module

public import Matrices.AdelicAdditiveRestrictionVolume
public import Matrices.PrescribedFiniteIntegral

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory IsDedekindDomain
open scoped Classical ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}

theorem finiteVolume_mul (g h : FiniteAdelicGL K a) :
    finiteVolume (g*h) = finiteVolume g * finiteVolume h := by
  let G := fun g : FiniteAdelicGL K a => (adelicGLProduct K a).symm (1,g)
  have he (g : FiniteAdelicGL K a) : adelicImageVolume (G g) = finiteVolume g := by
    let hu := Module.finBasis ℚ (Fin a → K)
    rw [adelicImageVolume_restrict hu.equivFun.symm]
    simp [G]
  rw [← he,← he,← he,← adelicImageVolume_mul]
  congr 1
  unfold G
  rw [← map_mul]
  simp

theorem finiteVolume_principal (g : GL (Fin n) ℚ) :
    ENNReal.ofReal |(algebraMap ℚ ℝ) g.val.det| * finiteVolume (principalFinite g) = 1 := by
  let φ := LinearEquiv.refl ℚ (Fin n → ℚ)
  have hu : restrictEntries φ φ g.val = g.val := by
    apply Matrix.mulVec_injective
    funext x
    exact restrictEntries_mulVec φ φ g.val x
  have he := adelicImageVolume_of_diagonal (principalGLMap (𝓞 ℚ) ℚ n g) ⟨g,rfl⟩
  rw [adelicImageVolume_restrict φ] at he
  change ENNReal.ofReal |(archAction φ (principalArch g)).val.det| *
    finiteVolume (principalFinite g) = 1 at he
  rw [archAction_principal,hu] at he
  rw [RingHom.map_det]
  exact he

theorem finiteVolume_lower (g : FiniteAdelicGL K a)
    (hi : ∀ i j, g.inv i j ∈ finInt K) : 1 ≤ finiteVolume g := by
  rw [← additiveFiniteUnit_mass K a]
  apply measure_mono
  intro x hx
  exact ⟨g.inv *ᵥ x, integralVec_mul _ hi hx,by rw [Matrix.mulVec_mulVec,g.val_inv,Matrix.one_mulVec]⟩

theorem finiteVolume_upper_integral (g : FiniteAdelicGL K a)
    (hi : ∀ i j, g.val i j ∈ finInt K) : finiteVolume g ≤ 1 := by
  rw [← additiveFiniteUnit_mass K a]
  apply measure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact integralVec_mul _ hi hx

end
end Matrices.Prescribed
