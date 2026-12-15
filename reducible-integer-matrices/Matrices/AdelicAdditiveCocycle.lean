module

public import Matrices.AdelicAdditiveSection
public import Matrices.AdelicAdditiveFactor
public import Matrices.AdelicAdditiveChange

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem adelicColumnCocycle (b : Fin (n+1)) (hb : 0 ≠ b) (g : AdelicGL K (n+1)) :
    ∀ᵐ x ∂adelicVectorHaar K (n+1), ∃ (v : AdelicVector K n) (Z : AdelicGL K n),
      g * additiveSection 0 b x =
        additiveSection 0 b (adelicVectorAction g x) * additiveStabilizer v Z ∧
      adelicImageVolume Z = adelicImageVolume g := by
  filter_upwards [additiveSection_ae K hb,adelicVectorAction_ae g (additiveSection_ae K hb)]
    with x hx hy
  have hh (i : Fin (n+1)) : (g.val * (additiveSection 0 b x).val) i 0 =
      (additiveSection 0 b (adelicVectorAction g x)).val i 0 := by
    rw [hy.2]
    simp only [mul_apply,hx.2]
    rfl
  obtain ⟨v,Z,hv⟩ := additiveStabilizer_factor g _ _ hh
  refine ⟨v,Z,hv,?_⟩
  have he := congrArg GeneralLinearGroup.det hv
  have hx' : GeneralLinearGroup.det (additiveSection 0 b x) = 1 := Units.ext hx.1
  have hy' : GeneralLinearGroup.det (additiveSection 0 b (adelicVectorAction g x)) = 1 := Units.ext hy.1
  rw [map_mul,map_mul,hx',hy',mul_one,one_mul,additiveStabilizer_det] at he
  apply (ENNReal.toReal_eq_toReal_iff' (adelicImageVolume_ne_top Z) (adelicImageVolume_ne_top g)).mp
  change adelicAdditiveModule Z = adelicAdditiveModule g
  rw [adelicAdditiveModule_det,adelicAdditiveModule_det,he]

end
end Matrices
