module

public import Matrices.AdelicAdditiveFiniteStab
public import Matrices.AdelicAdditiveReplacement
public import Matrices.AdelicAdditiveNonprimitive

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveStabilizer_arch (u : AdelicVector K n) (Y : AdelicGL K n) :
    (adelicGLProduct K (n+1) (additiveStabilizer u Y)).1 =
      additiveStabilizer (fun i => (u i).1) (adelicGLProduct K n Y).1 := by
  apply Units.ext
  change (additiveStabMat u Y.val).map Prod.fst =
    additiveStabMat _ (Y.val.map Prod.fst)
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp <;> rfl

theorem additiveStabilizer_finite (u : AdelicVector K n) (Y : AdelicGL K n) :
    (adelicGLProduct K (n+1) (additiveStabilizer u Y)).2 =
      additiveStabilizer (fun i => (u i).2) (adelicGLProduct K n Y).2 := by
  apply Units.ext
  change (additiveStabMat u Y.val).map Prod.snd =
    additiveStabMat _ (Y.val.map Prod.snd)
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp <;> rfl

theorem additiveStabilizer_integral_iff (s : AdelicGL K (n+1))
    (hs : (adelicGLProduct K (n+1) s).2 ∈ IntegralFiniteGL K (n+1))
    (u : AdelicVector K n) (Y : AdelicGL K n) :
    (adelicGLProduct K (n+1) (s * additiveStabilizer u Y)).2 ∈ IntegralFiniteGL K (n+1) ↔
      (∀ i, (u i).2 ∈ (integralFiniteMap K).range) ∧
        (adelicGLProduct K n Y).2 ∈ IntegralFiniteGL K n := by
  rw [map_mul,Prod.snd_mul,additiveStabilizer_finite,Subgroup.mul_mem_cancel_left _ hs,
    finiteIntegral_stabilizer]

theorem additiveStabilizer_module (s : AdelicGL K (n+1))
    (hs : s.val.det = 1) (u : AdelicVector K n) (Y : AdelicGL K n) :
    adelicImageVolume (s * additiveStabilizer u Y) = adelicImageVolume Y := by
  apply (ENNReal.toReal_eq_toReal_iff' (adelicImageVolume_ne_top _) (adelicImageVolume_ne_top _)).mp
  change adelicAdditiveModule _ = adelicAdditiveModule _
  have he : GeneralLinearGroup.det s = 1 := Units.ext hs
  rw [adelicAdditiveModule_det,adelicAdditiveModule_det,map_mul,he,one_mul,additiveStabilizer_det]

end
end Matrices
