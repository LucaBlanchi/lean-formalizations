module

public import Matrices.BlockUnipotentExactCell
public import Matrices.BlockUnipotentVolume
public import Matrices.AdelicAdditiveFrameMatrix

@[expose] public section
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Matrix MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
def adelicRectCell (n a : ℕ) : Set (RectAdelic K n a) :=
  pi univ (fun _ => pi univ (fun _ => additiveAdeleCell (𝓞 K) K))
instance adelicRectHaar_sigmaFinite (n a : ℕ) : SigmaFinite (rectHaar K n a) := by
  exact inferInstanceAs (SigmaFinite (Measure.pi (fun _ : Fin n => adelicVectorHaar K a)))
instance adelicRectHaar_haar (n a : ℕ) : (rectHaar K n a).IsAddHaarMeasure := by
  exact inferInstanceAs ((Measure.pi (fun _ : Fin n => adelicVectorHaar K a)).IsAddHaarMeasure)
theorem adelicRectCell_measurable (n a : ℕ) : MeasurableSet (adelicRectCell K n a) := by
  rw [show adelicRectCell K n a = ⋂ i : Fin n, ⋂ j : Fin a,
      (fun X : RectAdelic K n a => X i j) ⁻¹' additiveAdeleCell (𝓞 K) K by
    ext x
    constructor
    · intro h
      exact Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun j => h i (Set.mem_univ _) j (Set.mem_univ _)))
    · intro h i _ j _
      exact Set.mem_iInter.mp (Set.mem_iInter.mp h i) j]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    (additiveAdeleCell_measurable (𝓞 K) K).preimage Matrix.measurable_apply))
theorem adelicRectCell_volume (n a : ℕ) : rectHaar K n a (adelicRectCell K n a) = 1 := by
  change (Measure.pi (fun _ : Fin n => adelicVectorHaar K a)) (adelicRectCell K n a) = 1
  rw [adelicRectCell,Measure.pi_pi]
  simp only [show (pi univ fun _ : Fin a => additiveAdeleCell (𝓞 K) K) = adelicVectorCell K a from rfl,
    adelicVectorHaar_cell,Finset.prod_const_one]
theorem adelicRect_exact {r : ℕ} (m : Fin r → ℕ) (b : UpperPair r) :
    ExactCell (rectangularMap m (algebraMap K (AdeleRing (𝓞 K) K)) b).range
      (adelicRectCell K (m b.val.1) (m b.val.2)) := by
  let Γ := additiveCopies (Fin (m b.val.1))
    (additiveCopies (Fin (m b.val.2)) (AdeleRing.principalSubgroup (𝓞 K) K))
  have he : (rectangularMap m (algebraMap K (AdeleRing (𝓞 K) K)) b).range = Γ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact fun i j => ⟨y i j,rfl⟩
    · intro hx
      choose y hy using hx
      exact ⟨Matrix.of y,by apply Matrix.ext;intro i j;exact hy i j⟩
  rw [he]
  exact exactCell_product (Fin (m b.val.1))
    (exactCell_product (Fin (m b.val.2)) (additive_adele_exact (𝓞 K) K))
variable {r : ℕ} (m : Fin r → ℕ)
def adelicUnipotentCell : Set (blockUnipotent m (AdeleRing (𝓞 K) K)) :=
  unipotentCoordinateCell m (fun b => adelicRectCell K (m b.val.1) (m b.val.2))
def adelicUnipotentHaar : Measure (blockUnipotent m (AdeleRing (𝓞 K) K)) :=
  unipotentHaar m (AdeleRing (𝓞 K) K) (fun b => rectHaar K (m b.val.1) (m b.val.2))
theorem adelicUnipotent_exact :
    ∀ g : blockUnipotent m (AdeleRing (𝓞 K) K),
      ∃! γ : (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range,
        γ.val*g ∈ adelicUnipotentCell K m :=
  unipotentCoordinateCell_exact m _ _ (adelicRect_exact K m)
theorem adelicUnipotent_volume : adelicUnipotentHaar K m (adelicUnipotentCell K m) = 1 :=
  unipotentHaar_cell m _ _ _
    (fun _ => adelicRectCell_measurable K _ _) (fun _ => adelicRectCell_volume K _ _)
end
end Matrices
