module

public import Matrices.AdelicUnipotentCell
public import Matrices.BlockUnipotentRightMeasure
public import Matrices.ExactDomainRightIntegral

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Matrix MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {r : ℕ} (m : Fin r → ℕ)
local instance unipotentNumberField_countable : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable
local instance unipotentRationalGroup_countable : Countable (blockUnipotent m K) := by
  have hc : Countable (UnipotentCoordinates m K) :=
    inferInstanceAs (Countable (∀ a : UpperPair r, Fin (m a.val.1) → Fin (m a.val.2) → K))
  exact (unipotentCoordinatesEquiv m K).symm.injective.countable
local instance unipotentPrincipal_countable :
    Countable (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range := by
  let j (g : blockUnipotent m K) : (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range :=
    ⟨unipotentMap m _ g,⟨g,rfl⟩⟩
  have hs : Function.Surjective j := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  exact hs.countable
instance adelicUnipotentHaar_haar : (adelicUnipotentHaar K m).IsHaarMeasure := by
  unfold adelicUnipotentHaar
  infer_instance
instance adelicUnipotentHaar_right : (adelicUnipotentHaar K m).IsMulRightInvariant := by
  unfold adelicUnipotentHaar
  infer_instance

theorem adelicUnipotentCell_measurable : MeasurableSet (adelicUnipotentCell K m) :=
  unipotentCoordinateCell_measurable m _ _ (fun _ => adelicRectCell_measurable K _ _)

theorem adelicUnipotent_fundamental :
    IsFundamentalDomain (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range
      (adelicUnipotentCell K m) (adelicUnipotentHaar K m) :=
  IsFundamentalDomain.mk' (adelicUnipotentCell_measurable K m).nullMeasurableSet
    (adelicUnipotent_exact K m)

theorem adelicUnipotent_periodization (f : blockUnipotent m (AdeleRing (𝓞 K) K) → ℝ≥0∞) :
    ∫⁻ g, f g ∂adelicUnipotentHaar K m =
      ∑' γ : (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range,
        ∫⁻ g in adelicUnipotentCell K m, f (γ.val*g) ∂adelicUnipotentHaar K m :=
  (adelicUnipotent_fundamental K m).lintegral_eq_tsum'' f

theorem adelicUnipotent_right_integral
    {f : blockUnipotent m (AdeleRing (𝓞 K) K) → ℝ≥0∞}
    (hf : ∀ γ : (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range,
      ∀ g, f (γ.val*g)=f g) (t : blockUnipotent m (AdeleRing (𝓞 K) K)) :
    ∫⁻ g in adelicUnipotentCell K m, f (g*t) ∂adelicUnipotentHaar K m =
      ∫⁻ g in adelicUnipotentCell K m, f g ∂adelicUnipotentHaar K m :=
  exactDomain_right_integral _ _ (adelicUnipotent_exact K m)
    (adelicUnipotentCell_measurable K m) hf t
end
end Matrices
