module

public import Matrices.FiniteInvariantProbability
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Matrices.FiniteGeneralLinearSet
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

local instance matrixMeasAdd (A : Type*) [CommRing A] [MeasurableSpace A] [MeasurableAdd A] (n : ℕ) :
    MeasurableAdd (Matrix (Fin n) (Fin n) A) :=
  inferInstanceAs (MeasurableAdd (Fin n → Fin n → A))

local instance matrixMeasSingleton (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] (n : ℕ) :
    MeasurableSingletonClass (Matrix (Fin n) (Fin n) A) :=
  inferInstanceAs (MeasurableSingletonClass (Fin n → Fin n → A))

variable {O E : Type*} [CommRing O] [Field E] [Fintype E]
    [MeasurableSpace O] [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableAdd O] [MeasurableAdd E] (μ : Measure O) [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (ρ : O →+* E) (hr : Function.Surjective ρ)
    (hm : Measurable ρ) (n : ℕ)

def residueMatrixMeasure : Measure (Matrix (Fin n) (Fin n) O) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => μ))

include hr in
omit [Fintype E] [MeasurableSpace O] [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableAdd O] [MeasurableAdd E] in
 theorem residueMatrix_map_surjective : Function.Surjective
    (ρ.mapMatrix : Matrix (Fin n) (Fin n) O → Matrix (Fin n) (Fin n) E) := by
  intro M
  choose a ha using fun i j => hr (M i j)
  exact ⟨a,by ext i j;exact ha i j⟩

include hm in
omit [Fintype E] [MeasurableSingletonClass E] [MeasurableAdd O] [MeasurableAdd E] in
 theorem residueMatrix_map_measurable : Measurable
    (ρ.mapMatrix : Matrix (Fin n) (Fin n) O → Matrix (Fin n) (Fin n) E) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    hm.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

include hr hm in
 theorem residueMatrix_probability :
    residueMatrixMeasure μ n {M | (ρ.mapMatrix M).det ≠ 0} =
      ((finiteGLSet E n).card : ℝ≥0∞) *
        (Fintype.card (Matrix (Fin n) (Fin n) E) : ℝ≥0∞)⁻¹ := by
  let ν := Measure.map (ρ.mapMatrix : Matrix (Fin n) (Fin n) O → Matrix (Fin n) (Fin n) E)
    (residueMatrixMeasure μ n)
  have hM : (residueMatrixMeasure μ n).IsAddLeftInvariant := by
    unfold residueMatrixMeasure
    exact inferInstanceAs ((Measure.pi (fun _ : Fin n =>
      Measure.pi (fun _ : Fin n => μ))).IsAddLeftInvariant)
  have hν : ν.IsAddLeftInvariant :=
    isAddLeftInvariant_map ρ.mapMatrix.toAddMonoidHom.toAddHom
      (residueMatrix_map_measurable ρ hm n) (residueMatrix_map_surjective ρ hr n)
  have hp : ν univ = 1 := by
    simp only [ν,Measure.map_apply (residueMatrix_map_measurable ρ hm n) MeasurableSet.univ]
    change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => μ))) univ = 1
    exact measure_univ
  have he := finite_invariant_finset ν hp (finiteGLSet E n)
  simp only [ν,Measure.map_apply (residueMatrix_map_measurable ρ hm n) (Set.toFinite _).measurableSet] at he
  have hset : (ρ.mapMatrix : Matrix (Fin n) (Fin n) O → Matrix (Fin n) (Fin n) E) ⁻¹'
      (finiteGLSet E n : Set (Matrix (Fin n) (Fin n) E)) =
      {M | (ρ.mapMatrix M).det ≠ 0} := by
    ext M
    simp [finiteGLSet]
  rw [hset] at he
  exact he

end
end Matrices
