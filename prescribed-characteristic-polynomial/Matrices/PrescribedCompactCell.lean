module

public import Matrices.PrescribedRatGrid
public import Matrices.AdelicIntegralGL

@[expose] public section

namespace Matrices.Prescribed
open NumberField IsDedekindDomain MeasureTheory Set
open scoped ENNReal
noncomputable section

def compactCell (k l : ℕ) : Set (Matrix (Fin k) (Fin l) (FinRing ℚ)) :=
  univ.pi (fun _ => univ.pi (fun _ => Set.range (additiveIntegralMap (𝓞 ℚ) ℚ)))

theorem compactCell_measurable (k l : ℕ) : MeasurableSet (compactCell k l) :=
  MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ =>
    (additiveIntegralMap_compact (𝓞 ℚ) ℚ).measurableSet

theorem compactCell_mass (k l : ℕ) :
    additiveGrid (Fin k) (Fin l) (additiveFiniteHaar (𝓞 ℚ) ℚ) (compactCell k l) = 1 := by
  unfold compactCell additiveGrid
  simp only [Measure.pi_pi,additiveFiniteHaar_integral,Finset.prod_const_one]

variable {r : ℕ} (m : Fin r → ℕ)

def compactUpper : Set (UnipotentCoordinates m (FinRing ℚ)) :=
  univ.pi (fun p => compactCell (m p.val.1) (m p.val.2))

theorem compactUpper_measurable : MeasurableSet (compactUpper m) :=
  MeasurableSet.univ_pi fun _ => compactCell_measurable _ _

theorem compactUpper_mass :
    Measure.pi (upperGrid m (additiveFiniteHaar (𝓞 ℚ) ℚ)) (compactUpper m) = 1 := by
  erw [compactUpper,Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ => compactCell_mass _ _

def compactDiag : Set (∀ i,FiniteAdelicGL ℚ (m i)) :=
  univ.pi (fun i => (IntegralFiniteGL ℚ (m i) : Set _))

theorem compactDiag_measurable : MeasurableSet (compactDiag m) :=
  MeasurableSet.univ_pi fun _ => (integralFiniteGL_compact_open ℚ _).1.measurableSet

theorem compactDiag_mass :
    Measure.pi (fun i => finiteAdelicHaar ℚ (m i)) (compactDiag m) = 1 := by
  rw [compactDiag,Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ => finiteAdelicHaar_integral _ _

end
end Matrices.Prescribed
