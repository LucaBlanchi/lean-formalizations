module

public import Matrices.AdelicAdditiveArchScalar
public import Matrices.AdelicAdditiveFiniteFibre

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveArchDet (G : ArchAdelicGL K n) : ℝ≥0∞ :=
  (∏ i : RealPlaces K, ENNReal.ofReal ‖((archGLSplit K n G).1 i).val.det‖) *
    ∏ j : ComplexPlaces K, (ENNReal.ofReal ‖((archGLSplit K n G).2 j).val.det‖)^2

theorem additiveIntegral_det (g : AdelicGL K n)
    (hg : (adelicGLProduct K n g).2 ∈ IntegralFiniteGL K n) :
    g.val.det.2 ∈ (additiveIntegralMap (𝓞 K) K).range := by
  obtain ⟨A,hA⟩ := hg.1
  let f := RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  refine ⟨A.det,?_⟩
  have he : (integralFiniteMap K).mapMatrix A = f.mapMatrix g.val := hA
  exact ((integralFiniteMap K).map_det A).trans
    ((congrArg Matrix.det he).trans (f.map_det g.val).symm)

theorem additiveArch_det (g : AdelicGL K n) (hg : (adelicGLProduct K n g).2 ∈ IntegralFiniteGL K n) :
    adelicImageVolume g = additiveArchDet (adelicGLProduct K n g).1 := by
  have hi : (adelicGLProduct K n g⁻¹).2 ∈ IntegralFiniteGL K n := by
    rw [map_inv];exact (IntegralFiniteGL K n).inv_mem hg
  have he : additiveArchWeight (additiveArchUnit (GeneralLinearGroup.det g)).val =
      additiveArchDet (adelicGLProduct K n g).1 := by
    unfold additiveArchWeight additiveArchDet
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      let p : mixedEmbedding.mixedSpace K →+* ℝ :=
        ⟨⟨⟨fun x => x.1 i,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
      let f : AdeleRing (𝓞 K) K →+* ℝ := p.comp
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp
          (RingHom.fst _ (FiniteAdeleRing (𝓞 K) K)))
      exact congrArg (fun x : ℝ => ENNReal.ofReal ‖x‖) (f.map_det g.val)
    · apply Finset.prod_congr rfl
      intro i _
      let p : mixedEmbedding.mixedSpace K →+* ℂ :=
        ⟨⟨⟨fun x => x.2 i,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
      let f : AdeleRing (𝓞 K) K →+* ℂ := p.comp
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp
          (RingHom.fst _ (FiniteAdeleRing (𝓞 K) K)))
      exact congrArg (fun x : ℂ => (ENNReal.ofReal ‖x‖)^2) (f.map_det g.val)
  rw [← he]
  apply (ENNReal.toReal_eq_toReal_iff' (adelicImageVolume_ne_top g) (by
    unfold additiveArchWeight
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mp
  change adelicAdditiveModule g = _
  rw [adelicAdditiveModule_det]
  exact additiveScalar_arch _ (additiveIntegral_det g hg) (additiveIntegral_det g⁻¹ hi)

end
end Matrices
