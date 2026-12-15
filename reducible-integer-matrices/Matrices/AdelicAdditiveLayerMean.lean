module

public import Matrices.AdelicAdditiveResidualReduce
public import Matrices.AdelicAdditiveTopShift
public import Matrices.AdelicAdditiveLayer

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n h : ℕ} {m : Fin (n+h+2) → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "U" => blockUnipotent m A
local notation "φ" => algebraMap K A

def upperLayerL (m : Fin (n+h+2) → ℕ) (i : Fin n) := m (windowL h i.castSucc)
def upperLayerR (m : Fin (n+h+2) → ℕ) (i : Fin n) := m (windowR h i.succ)
local notation "a" => upperLayerL (n:=n) (h:=h) m
local notation "b" => upperLayerR (n:=n) (h:=h) m

def upperLayer (M : BlockFamily m A) (u : U) : AdelicLayer a b K :=
  fun i => upperConj M u (windowL h i.castSucc) (windowR h i.succ)

theorem upperLayer_measurable (M : BlockFamily m A) :
    Measurable (upperLayer (n:=n) (h:=h) M) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval_matrix
  intro j k
  let f (u : U) := u.val.inv * flattenBlock M * u.val.val
  have hc : Continuous f :=
    (((Units.continuous_val.comp continuous_inv).comp continuous_subtype_val).mul
      continuous_const).mul (Units.continuous_val.comp continuous_subtype_val)
  exact ((continuous_apply_apply (⟨windowL h i.castSucc,j⟩ : BlockIndex m)
    (⟨windowR h i.succ,k⟩ : BlockIndex m)).comp hc).measurable

theorem upperLayer_average {I : Type*} [Countable I]
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) K)
    (Z : ∀ i j, Matrix (Fin (m i)) (Fin (m j)) K)
    (hZ : ∀ i, Z i i = B i)
    (hs : ∀ i : Fin n, OffsetStep (B (windowL h i.castSucc)) (B (windowL h i.succ))
      (B (windowR h i.castSucc)) (B (windowR h i.succ))
      (Z (windowL h i.castSucc) (windowL h i.succ)) (Z (windowR h i.castSucc) (windowR h i.succ)))
    (M : I → BlockFamily m A)
    (hM : ∀ z i j, j < i → M z i j = 0)
    (hd : ∀ z i, M z i i = (B i).map φ)
    (hz : ∀ z (i j : Fin (n+h+2)), j.val=i.val+1 →
      ∃ P : Matrix (Fin (m i)) (Fin (m j)) A,
        M z i j = (Z i j).map φ + P * M z j j - M z i i * P)
    (w : I → U → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    (hl : ∀ z (u v : U),
      (∀ i j : Fin (n+h+2), i ≤ j → j.val - i.val < h+2 →
        upperConj (M z) u i j = upperConj (M z) v i j) → w z u = w z v)
    (f : AdelicLayer a b K → ℝ≥0∞) (hf : Measurable f)
    (hp : ∀ γ : (unipotentMap m φ).range, ∀ u : U,
      (∑' z, w z (γ.val*u) * layerPeriod (layerDiagonal a b K).range f
        (upperLayer (n:=n) (h:=h) (M z) (γ.val*u))) =
      ∑' z, w z u * layerPeriod (layerDiagonal a b K).range f (upperLayer (n:=n) (h:=h) (M z) u)) :
    (∫⁻ u in adelicUnipotentCell K m, ∑' z, w z u *
        layerPeriod (layerDiagonal a b K).range f (upperLayer (n:=n) (h:=h) (M z) u)
        ∂adelicUnipotentHaar K m) =
      (∫⁻ u in adelicUnipotentCell K m, ∑' z, w z u ∂adelicUnipotentHaar K m) *
        ∫⁻ x, f x ∂layerAddHaar a b K := by
  let L : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K := fun i => B (windowL h i.castSucc)
  let R : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K := fun i => B (windowR h i.succ)
  have hν : IsFiniteMeasure ((adelicUnipotentHaar K m).restrict (adelicUnipotentCell K m)) :=
    ⟨by rw [Measure.restrict_apply_univ,adelicUnipotent_volume]; exact ENNReal.one_lt_top⟩
  have hadd : MeasurableAdd₂ (AdelicLayer a b K) := by
    constructor
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval_matrix
    intro j k
    exact (Matrix.measurable_apply.comp ((measurable_pi_apply i).comp measurable_fst)).add
      (Matrix.measurable_apply.comp ((measurable_pi_apply i).comp measurable_snd))
  have hsc : SecondCountableTopology U := by
    have hc : SecondCountableTopology (UnipotentCoordinates m A) :=
      inferInstanceAs (SecondCountableTopology (∀ i : UpperPair (n+h+2), Fin (m i.val.1) → Fin (m i.val.2) → A))
    exact (unipotentCoordinatesHomeomorph m A).symm.isEmbedding.secondCountableTopology
  apply layerPeriod_remove _ (layerAddCell_exact a b K) (layerAddCell_measurable a b K)
    (layerAddCell_volume a b K) (layerOperator_measurable L R) (layerOperator_rational L R)
    hf w (fun z => upperLayer (n:=n) (h:=h) (M z)) hw
    (fun z => upperLayer_measurable (n:=n) (h:=h) (M z))
  · exact adelicUnipotent_right_integral K m (f := fun u => ∑' z, w z u * layerPeriod (layerDiagonal a b K).range f (upperLayer (n:=n) (h:=h) (M z) u)) hp
  · intro x
    obtain ⟨V,hV⟩ := top_shift (m:=m) (n:=n) (h:=h) x
    refine ⟨V,?_⟩
    intro z u
    obtain ⟨hv,he⟩ := hV (M z) u (hM z)
    refine ⟨hl z _ _ hv,?_⟩
    funext i
    simp_rw [hd] at he
    exact he i
  · intro t
    obtain ⟨V,hV⟩ := simultaneous_offset (m:=m) (n:=n) (h:=h) φ B Z hZ hs t
    refine ⟨V,?_⟩
    intro z u
    obtain ⟨hv,x,he⟩ := hV (M z) u (hM z) (hd z) (hz z)
    exact ⟨hl z _ _ hv,x,funext he⟩

end
end Matrices.Prescribed
