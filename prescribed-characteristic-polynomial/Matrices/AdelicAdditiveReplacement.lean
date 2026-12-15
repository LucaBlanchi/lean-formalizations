module

public import Matrices.AdelicAdditiveIntegral
public import Matrices.AdelicAdditiveChart

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveFibre_eq (μ : Measure (AdelicGL K n)) [μ.IsMulLeftInvariant]
    (f : AdelicGL K (n+1) → ℝ≥0∞) (s t : AdelicGL K (n+1))
    (hd : s.val.det = t.val.det) (hc : ∀ i, s.val i 0 = t.val i 0) :
    additiveFibre μ f s = additiveFibre μ f t := by
  obtain ⟨v,Z,hv⟩ := additiveStabilizer_factor 1 s t (by simpa)
  rw [one_mul] at hv
  have he : GeneralLinearGroup.det Z = 1 := by
    have hh : GeneralLinearGroup.det s = GeneralLinearGroup.det t := Units.ext hd
    rw [hv,map_mul,additiveStabilizer_det] at hh
    exact mul_left_cancel (hh.trans (mul_one _).symm)
  have ht : adelicImageVolume Z = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (adelicImageVolume_ne_top Z) ENNReal.one_ne_top).mp
    change adelicAdditiveModule Z = _
    rw [adelicAdditiveModule_det,he,map_one,ENNReal.toReal_one]
  rw [hv,additiveFibre_translate,ht,one_mul]

theorem additiveFibre_integral (b : Fin (n+1)) (hb : 0 ≠ b)
    (s : AdelicGL K (n+1)) (hs : s.val.det = 1)
    (hx : localPrimitive (fun i => (s.val i 0).2)) :
    ∃ t : AdelicGL K (n+1), (adelicGLProduct K (n+1) t).1 = (adelicGLProduct K (n+1) s).1 ∧
      (adelicGLProduct K (n+1) t).2 ∈ IntegralFiniteGL K (n+1) ∧ t.val.det = 1 ∧
      (∀ i, t.val i 0 = s.val i 0) ∧
      ∀ (μ : Measure (AdelicGL K n)) [μ.IsMulLeftInvariant] (f : AdelicGL K (n+1) → ℝ≥0∞),
        additiveFibre μ f s = additiveFibre μ f t := by
  obtain ⟨g,hg,hd,hc⟩ := integralColumn_completion b hb _ hx
  let e := adelicGLProduct K (n+1)
  let t := e.symm ((e s).1,g)
  have ht : e t = ((e s).1,g) := e.apply_symm_apply _
  have he : t.val.det = 1 := by
    apply Prod.ext
    · let f := RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
      exact (f.map_det t.val).trans ((f.map_det s.val).symm.trans ((congrArg f hs).trans (map_one f)))
    · let f := RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
      exact (f.map_det t.val).trans hd
  have hj (i) : t.val i 0 = s.val i 0 := Prod.ext rfl (hc i)
  exact ⟨t,by change (e t).1 = (e s).1;rw [ht],(show (e t).2 ∈ _ by rw [ht];exact hg),he,hj,
    fun μ _ f => additiveFibre_eq μ f s t (hs.trans he.symm) fun i => (hj i).symm⟩

end
end Matrices
