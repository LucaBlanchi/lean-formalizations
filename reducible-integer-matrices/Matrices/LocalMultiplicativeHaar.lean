module

public import Matrices.LocalScalarMap
public import Matrices.ScaledComap
public import Matrices.UnitsBorel
public import Mathlib.Topology.Algebra.IsOpenUnits

@[expose] public section

namespace Matrices
open Set MeasureTheory Topology
open scoped ENNReal
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    (O : Subring F) (hO : ν (O : Set F) = 1) (ho : IsOpen (O : Set F))

local instance scalarUnits_borel : BorelSpace Fˣ :=
  units_borel_of_inducing _ Units.isEmbedding_val₀.isInducing

def localUnitAdditive : Measure Fˣ := ν.comap Units.val

def localUnitWeight (u : Fˣ) : ℝ := (localScalarModule ν (O : Set F) hO u)⁻¹

def localUnitWeighted : Measure Fˣ :=
  (localUnitAdditive ν).withDensity (fun u => ENNReal.ofReal (localUnitWeight ν O hO u))

 theorem localUnitAdditive_scaled (c : Fˣ) :
    Measure.map (fun x : Fˣ => c*x) (localUnitAdditive ν) =
      ENNReal.ofReal ((localScalarModule ν (O : Set F) hO c)⁻¹) • localUnitAdditive ν := by
  have hj : MeasurableEmbedding (Units.val : Fˣ → F) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  apply scaled_comap hj (scalarAddEquiv_continuous c).measurable
    (scalarAddEquiv c).injective (mul_left_surjective c) (fun _ => rfl)
  exact localScalarModule_map ν (O : Set F) hO c

include ho in
 theorem localUnitWeighted_preserving (P Q : Fˣ) :
    MeasurePreserving (fun x => P*x*Q) (localUnitWeighted ν O hO) (localUnitWeighted ν O hO) := by
  have hw : Measurable (fun u => ENNReal.ofReal (localUnitWeight ν O hO u)) :=
    (localScalarModule_continuous ν O hO ho).measurable.inv.ennreal_ofReal
  have hp := localScalarModule_pos ν (O : Set F) hO (P*Q)
  have he : (fun x : Fˣ => P*x*Q) = (fun x => (P*Q)*x) := by funext x;ac_rfl
  rw [he]
  apply Prescribed.weighted_preserving (μ:=localUnitAdditive ν)
    (continuous_const.mul continuous_id).measurable hw
    (c:=ENNReal.ofReal ((localScalarModule ν (O : Set F) hO (P*Q))⁻¹))
    (by positivity) (by finiteness) (localUnitAdditive_scaled ν O hO (P*Q))
  intro x
  change ENNReal.ofReal ((localScalarModule ν (O : Set F) hO ((P*Q)*x))⁻¹) =
    ENNReal.ofReal ((localScalarModule ν (O : Set F) hO (P*Q))⁻¹) *
      ENNReal.ofReal ((localScalarModule ν (O : Set F) hO x)⁻¹)
  rw [map_mul,mul_inv,ENNReal.ofReal_mul (inv_pos.mpr hp).le]

omit [SecondCountableTopology F] [LocallyCompactSpace F] in
 theorem localUnitAdditive_finite : IsFiniteMeasureOnCompacts (localUnitAdditive ν) where
  lt_top_of_isCompact S hS := by
    have hj : MeasurableEmbedding (Units.val : Fˣ → F) :=
      IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
    rw [localUnitAdditive,hj.comap_apply]
    exact (hS.image Units.continuous_val).measure_lt_top

omit [SecondCountableTopology F] [LocallyCompactSpace F] in
 theorem localUnitAdditive_openPos : Measure.IsOpenPosMeasure (localUnitAdditive ν) where
  open_pos S hS hn := by
    have hj : MeasurableEmbedding (Units.val : Fˣ → F) :=
      IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
    rw [localUnitAdditive,hj.comap_apply]
    exact (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap S hS).measure_ne_zero ν (hn.image _)

include ho in
 theorem localUnitWeighted_isHaar : (localUnitWeighted ν O hO).IsHaarMeasure := by
  have hfin := localUnitAdditive_finite ν
  have hpos := localUnitAdditive_openPos ν
  apply Prescribed.gl_haar_of_weight
    (j:=id) MeasurableEmbedding.id (Homeomorph.refl Fˣ).isOpenMap continuous_id (localUnitAdditive ν)
    (localUnitWeight ν O hO)
    ((localScalarModule_continuous ν O hO ho).measurable.inv)
    ((localScalarModule_continuous ν O hO ho).inv₀ (fun u => (localScalarModule_pos ν (O : Set F) hO u).ne'))
    (fun u => inv_pos.mpr (localScalarModule_pos ν (O : Set F) hO u))
    1 one_ne_zero ENNReal.one_ne_top (localUnitWeighted ν O hO) ?_
    (localUnitWeighted_preserving ν O hO ho)
  rw [one_smul]
  exact (Measure.comap_id _).symm

end
end Matrices
