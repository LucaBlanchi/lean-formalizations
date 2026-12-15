module

public import Matrices.CentralizerSingle

@[expose] public section
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_scalar_product (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : (AdeleRing (𝓞 K) K)ˣ)
    (hi : ∀ w ∉ S, z.val.2 w ∈ w.adicCompletionIntegers K ∧ z.inv.2 w ∈ w.adicCompletionIntegers K) :
    adelicScalarModule z = (additiveArchWeight (additiveArchUnit z).val).toReal *
      ∏ v ∈ S, localAdicModule K v (centralizerEvalUnit v z) := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.prod_empty,mul_one]
    exact additiveScalar_arch z (additive_finite_membership.mpr fun w => (hi w (by simp)).1)
      (additive_finite_membership.mpr fun w => (hi w (by simp)).2)
  | @insert v S hv ih =>
    obtain ⟨x,hx,hx'⟩ := additiveEval_unit (.inr v) (additiveEval (.inr v) z.val)
       (show (centralizerEvalUnit v z).val ≠ 0 from Units.ne_zero _)
    have haz : x.val.1 = 1 := funext fun i => hx' (.inl i) (by simp)
    have hfz : ∀ w, w ≠ v → x.val.2 w = 1 :=
      fun w hw => hx' (.inr w) (by simpa using hw)
    let y := x⁻¹*z
    have hxy : x*y = z := by simp [y]
    have hvz : centralizerEvalUnit v x = centralizerEvalUnit v z := Units.ext hx
    have hwz (w) (hw : w ≠ v) : centralizerEvalUnit w y = centralizerEvalUnit w z := by
      have hh : centralizerEvalUnit w x = 1 := Units.ext (hfz w hw)
      rw [show y = x⁻¹*z from rfl,map_mul,map_inv,hh,inv_one,one_mul]
    have hy (w) (hw : w ∉ S) : y.val.2 w ∈ w.adicCompletionIntegers K ∧
        y.inv.2 w ∈ w.adicCompletionIntegers K := by
      change (centralizerEvalUnit w y).val ∈ w.adicCompletionIntegers K ∧
        (centralizerEvalUnit w y).inv ∈ w.adicCompletionIntegers K
      by_cases hwv : w = v
      · subst w
        have h1 : centralizerEvalUnit v y = 1 := by rw [show y = x⁻¹*z from rfl,map_mul,map_inv,hvz,inv_mul_cancel]
        rw [h1]
        exact ⟨one_mem _,one_mem _⟩
      rw [hwz w hwv]
      exact hi w (by simp [hwv,hw])
    have har : (additiveArchUnit y).val = (additiveArchUnit z).val := by
      have hz : x.val.1 * y.val.1 = z.val.1 := congrArg (fun t : (AdeleRing (𝓞 K) K)ˣ => t.val.1) hxy
      rw [haz,one_mul] at hz
      exact congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace K) hz
    rw [← congrArg adelicScalarModule hxy,map_mul,centralizer_single x v haz hfz,hvz,ih y hy,har,
      Finset.prod_insert hv,mul_left_comm]
    congr 2
    exact Finset.prod_congr rfl fun w hw => congrArg (localAdicModule K w)
      (hwz w (by rintro rfl;exact hv hw))

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_local_det_integral (g : AdelicGL K n) (v : HeightOneSpectrum (𝓞 K))
    (hv : additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v)) :
    g.val.det.2 v ∈ v.adicCompletionIntegers K := by
  let A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) :=
    .of fun i j => ⟨_,hv.1 i j⟩
  let e : AdeleRing (𝓞 K) K →+* v.adicCompletion K := additiveEval (.inr v)
  let f : v.adicCompletionIntegers K →+* v.adicCompletion K :=
    (v.adicCompletionIntegers K).toSubring.subtype
  have he : f.mapMatrix A = e.mapMatrix g.val := rfl
  have heq : g.val.det.2 v = f A.det :=
    (e.map_det g.val).trans ((congrArg Matrix.det he.symm).trans (f.map_det A).symm)
  rw [heq]
  exact A.det.property

theorem centralizer_adelic_product (g : AdelicGL K n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∉ S, additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v)) :
    adelicAdditiveModule g = (additiveArchDet (adelicGLProduct K n g).1).toReal *
      ∏ v ∈ S, localAdicModule K v (centralizerEvalUnit v (GeneralLinearGroup.det g)) := by
  rw [adelicAdditiveModule_det,←centralizer_archdet]
  apply centralizer_scalar_product
  intro v hv
  refine ⟨centralizer_local_det_integral g v (hs v hv),?_⟩
  change ((GeneralLinearGroup.det g)⁻¹).val.2 v ∈ _
  rw [← map_inv]
  exact centralizer_local_det_integral g⁻¹ v (by
    rw [map_inv];exact (additiveTail n (.inr v)).inv_mem (hs v hv))

theorem centralizer_product_ennreal (g : AdelicGL K n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∉ S, additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v)) :
    ENNReal.ofReal (adelicAdditiveModule g) = additiveArchDet (adelicGLProduct K n g).1 *
      ∏ v ∈ S, ENNReal.ofReal (localAdicModule K v (centralizerEvalUnit v (GeneralLinearGroup.det g))) := by
  have ht : additiveArchDet (adelicGLProduct K n g).1 ≠ ∞ := by
    unfold additiveArchDet
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [centralizer_adelic_product g S hs,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg (fun v _ => (localAdicModule_pos K v _).le)

end
end Matrices
