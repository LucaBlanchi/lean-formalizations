module

public import Matrices.PrescribedRatSplit
public import Matrices.PrescribedSplitMeasure
public import Matrices.AdelicAdditiveJoin
public import Matrices.BlockUnipotentMeasure

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory IsDedekindDomain
open scoped ENNReal
noncomputable section

theorem pair_preserving {ι : Type} [Fintype ι] {X Y Z : ι → Type}
    [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)] [∀ i,MeasurableSpace (Z i)]
    {μ : ∀ i,Measure (X i)} {ν : ∀ i,Measure (Y i)} {ρ : ∀ i,Measure (Z i)}
    [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)] [∀ i,SigmaFinite (ρ i)]
    {f : ∀ i,X i × Y i → Z i}
    (h : ∀ i,MeasurePreserving (f i) ((μ i).prod (ν i)) (ρ i)) :
    MeasurePreserving
      (fun p : (∀ i,X i) × (∀ i,Y i) => fun i => f i (p.1 i,p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi ρ) := by
  simpa using split_preserving (μ:=μ) (ν:=ν) (ρ:=ρ) (f:=f) (w:=fun _ _ => 1)
    (fun i => (h i).measurable) (fun _ => measurable_const) (fun i => by simpa using h i)

variable {r : ℕ} (m : Fin r → ℕ)

abbrev upperGrid {R : Type} [MeasurableSpace R] (μ : Measure R) (a : UpperPair r) :=
  additiveGrid (Fin (m a.val.1)) (Fin (m a.val.2)) μ

def joinUpper (z : UnipotentCoordinates m ℝ × UnipotentCoordinates m (FinRing ℚ)) :
    UnipotentCoordinates m RatA :=
  fun p i j => ratSplit.symm (z.1 p i j,z.2 p i j)

theorem joinUpper_preserving : MeasurePreserving (joinUpper m)
    ((Measure.pi (upperGrid m (volume : Measure ℝ))).prod
      (Measure.pi (upperGrid m (additiveFiniteHaar (𝓞 ℚ) ℚ))))
    (Measure.pi (upperGrid m (additiveAdeleHaar (𝓞 ℚ) ℚ))) := by
  exact pair_preserving (μ:=upperGrid m (volume : Measure ℝ))
    (ν:=upperGrid m (additiveFiniteHaar (𝓞 ℚ) ℚ))
    (ρ:=upperGrid m (additiveAdeleHaar (𝓞 ℚ) ℚ))
    (f:=fun _ z i j => ratSplit.symm (z.1 i j,z.2 i j))
    (fun a => additive_join _ _ _ _ ratSplit_symm_preserving)

end
end Matrices.Prescribed
