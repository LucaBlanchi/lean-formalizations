module

public import Matrices.AdelicUnipotentRight
public import Matrices.CoupledRightUnfold

@[expose] public section
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {r : ℕ} (m : Fin r → ℕ)
local instance coupledK_countable : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
local instance coupledRational_countable : Countable (blockUnipotent m K) := by
  have h : Countable (UnipotentCoordinates m K) :=
    inferInstanceAs (Countable (∀ a : UpperPair r,Fin (m a.val.1) → Fin (m a.val.2) → K))
  exact (unipotentCoordinatesEquiv m K).symm.injective.countable
variable {Γ H : Type*} [Group Γ] [Group H] [Countable Γ]
    [MeasurableSpace H] [MeasurableMul H] [MeasurableInv H]
theorem adelic_coupled_unfold (j : Γ →* H) (hj : Function.Injective j)
    (μ : Measure H) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (D : Set H) (hm : MeasurableSet D) (hD : ∀ x : H,∃! a : j.range,a.val*x ∈ D)
    (dmap : Γ → Prescribed.BlockGL m K)
    {F : H → blockUnipotent m (AdeleRing (𝓞 K) K) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ h,∫⁻ u,F h u ∂adelicUnipotentHaar K m ∂μ =
      ∫⁻ h in Inv.inv ⁻¹' D,∫⁻ u in Inv.inv ⁻¹' adelicUnipotentCell K m,
        ∑' d : Γ,∑' v : blockUnipotent m K,
          F (h*j d) (adelicUnipotentDiagonal K m (dmap d) u *
            unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K)) v) ∂adelicUnipotentHaar K m ∂μ := by
  exact coupled_right_unfold j hj
    (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K)))
    (unipotentMap_injective m _ (diagonalAdele_injective K))
    μ (adelicUnipotentHaar K m) D (adelicUnipotentCell K m) hm
    (adelicUnipotentCell_measurable K m) hD (adelicUnipotent_exact K m)
    (fun d => (adelicUnipotentDiagonalEquiv K m (dmap d)).toMonoidHom)
    (fun d => rationalUnipotentDiagonalEquiv K m (dmap d))
    (fun d => adelicUnipotentDiagonal_preserving K m (dmap d))
    (fun d v => (unipotentDiagonalConj_map m (algebraMap K (AdeleRing (𝓞 K) K)) (dmap d) v).symm) hF
end
end Matrices
