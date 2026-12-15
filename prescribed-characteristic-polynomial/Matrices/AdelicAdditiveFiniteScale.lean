module

public import Matrices.AdelicAdditiveArchPreserve
public import Matrices.AdelicAdditiveCoordinates

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}

def finiteVolume (g : FiniteAdelicGL K a) : ℝ≥0∞ :=
  additiveFiniteVector K a (g.val.mulVec '' additiveFiniteUnit K a)

theorem FinCoords.preserving (e : FinCoords K n a) :
    MeasurePreserving e.u (additiveFiniteVector ℚ n) (additiveFiniteVector K a) := by
  let μ := additiveFiniteVector ℚ n
  let ν := additiveFiniteVector K a
  have hμ : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hν : ν.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hh : (μ.map e.u).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ e.u e.cont e.symm
  have hs : ν (additiveFiniteUnit K a) = 1 := additiveFiniteUnit_mass _ _
  have hx : μ.map e.u (additiveFiniteUnit K a) = 1 := by
    rw [Measure.map_apply e.cont.measurable (additiveFiniteUnit_measurable K a)]
    rw [show e.u ⁻¹' additiveFiniteUnit K a = additiveFiniteUnit ℚ n from Set.ext e.integers]
    exact additiveFiniteUnit_mass ℚ _
  have hLC := finite_adeles_locallyCompact K
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map e.u) ν
  refine ⟨e.cont.measurable,?_⟩
  let c := Measure.addHaarScalarFactor (μ.map e.u) ν
  have heq : μ.map e.u = c • ν := h
  have hc : (c : ℝ≥0∞) = 1 := by
    rw [heq,Measure.smul_apply,hs] at hx
    simpa using hx
  have h1 : c = 1 := ENNReal.coe_injective (by simpa using hc)
  rwa [h1,one_smul] at heq

theorem FinCoords.finiteVolume_action (e : FinCoords K n a) (g : FiniteAdelicGL K a) :
    finiteVolume (e.action g) = finiteVolume g := by
  let U := additiveFiniteUnit K a
  let h : (Fin n → FinRing ℚ) ≃ᵐ (Fin a → FinRing K) :=
    ⟨e.u.toEquiv,e.cont.measurable,e.symm.measurable⟩
  have he : h ⁻¹' (g.val.mulVec '' U) = (e.action g).val.mulVec '' additiveFiniteUnit ℚ n := by
    ext x
    constructor
    · rintro ⟨y,hy,hx⟩
      obtain ⟨z,rfl⟩ := e.u.surjective y
      exact ⟨z,(e.integers _).mp hy,e.u.injective ((e.matrix_apply _ _).trans hx)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.u y,(e.integers _).mpr hy,(e.matrix_apply _ _).symm⟩
  unfold finiteVolume
  rw [← e.preserving.map_eq]
  exact ((h.map_apply _).trans (congrArg (additiveFiniteVector ℚ n) he)).symm

end
end Matrices.Prescribed
