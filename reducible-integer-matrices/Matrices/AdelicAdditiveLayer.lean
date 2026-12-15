module

public import Matrices.AdelicUnipotentIntegration
public import Matrices.AdelicAdditiveResidual

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {n : ℕ} (a b : Fin n → ℕ) (K : Type*) [Field K] [NumberField K]

abbrev OffsetLayer (R : Type*) := ∀ i, Matrix (Fin (a i)) (Fin (b i)) R
abbrev AdelicLayer := OffsetLayer a b (AdeleRing (𝓞 K) K)

def layerAddHaar : Measure (AdelicLayer a b K) :=
  Measure.pi (fun i => rectHaar K (a i) (b i))
def layerAddCell : Set (AdelicLayer a b K) :=
  Set.univ.pi (fun i => adelicRectCell K (a i) (b i))

theorem layerAddCell_measurable : MeasurableSet (layerAddCell a b K) :=
  MeasurableSet.univ_pi (fun _ => adelicRectCell_measurable K _ _)

theorem layerAddCell_volume : layerAddHaar a b K (layerAddCell a b K) = 1 := by
  rw [layerAddHaar,layerAddCell,Measure.pi_pi]
  simp only [adelicRectCell_volume, Finset.prod_const_one]

instance layerAddHaar_left : (layerAddHaar a b K).IsAddLeftInvariant := by
  unfold layerAddHaar
  infer_instance

def layerDiagonal : OffsetLayer a b K →+ AdelicLayer a b K where
  toFun x i := (x i).map (algebraMap K (AdeleRing (𝓞 K) K))
  map_zero' := by ext i j k; simp
  map_add' x y := by ext i j k; simp

instance layerDiagonal_countable : Countable (layerDiagonal a b K).range := by
  let : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let : Countable (OffsetLayer a b K) := by unfold OffsetLayer Matrix; infer_instance
  exact Set.countable_range (layerDiagonal a b K)

theorem layerAddCell_exact : ExactCell (layerDiagonal a b K).range (layerAddCell a b K) := by
  intro x
  have H (i : Fin n) (j : Fin (a i)) (k : Fin (b i)) :
      ∃! q : K, algebraMap K (AdeleRing (𝓞 K) K) q + x i j k ∈ additiveAdeleCell (𝓞 K) K := by
    obtain ⟨⟨_,q,rfl⟩,hq,hu⟩ := additive_adele_exact (𝓞 K) K (x i j k)
    refine ⟨q,hq,?_⟩
    intro z hz
    exact diagonalAdele_injective K (congrArg Subtype.val (hu ⟨_,z,rfl⟩ hz))
  let q : OffsetLayer a b K := fun i => Matrix.of fun j k => (H i j k).choose
  refine ⟨⟨_,q,rfl⟩,fun i _ j _ k _ => (H i j k).choose_spec.1,?_⟩
  rintro ⟨_,z,rfl⟩ hz
  have he : z = q := by
    ext i j k
    exact (H i j k).choose_spec.2 _ (hz i trivial j trivial k trivial)
  subst z
  rfl

variable {a b K} (B : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K)
  (C : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)

def layerOperator : AdelicLayer a b K →+ AdelicLayer a b K where
  toFun x i := x i * (C i).map (algebraMap K (AdeleRing (𝓞 K) K)) -
    (B i).map (algebraMap K (AdeleRing (𝓞 K) K)) * x i
  map_zero' := by ext1; simp
  map_add' x y := by ext1; simp only [Pi.add_apply,Matrix.add_mul,Matrix.mul_add]; abel

theorem layerOperator_measurable : Measurable (layerOperator B C) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval_matrix
  intro j k
  simp only [layerOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk,Matrix.sub_apply,Matrix.mul_apply]
  exact (Finset.measurable_sum _ fun _ _ => (Matrix.measurable_apply.comp (measurable_pi_apply i)).mul measurable_const).sub
    (Finset.measurable_sum _ fun _ _ => measurable_const.mul (Matrix.measurable_apply.comp (measurable_pi_apply i)))

theorem layerOperator_rational : ∀ x ∈ (layerDiagonal a b K).range,
    layerOperator B C x ∈ (layerDiagonal a b K).range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => x i * C i - B i * x i,?_⟩
  funext i
  let φ := algebraMap K (AdeleRing (𝓞 K) K)
  change (x i * C i - B i * x i).map φ =
    (x i).map φ * (C i).map φ - (B i).map φ * (x i).map φ
  rw [Matrix.map_sub φ (map_sub φ),Matrix.map_mul,Matrix.map_mul]

end
end Matrices.Prescribed
