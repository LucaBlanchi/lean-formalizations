module

public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {A : Type*} [MeasurableSpace A] (I J : Type*) [Fintype I] [Fintype J]
    (μ : Measure A) [SigmaFinite μ]

theorem additive_uncurry :
    MeasurePreserving (MeasurableEquiv.curry I J A).symm
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ))) (Measure.pi (fun _ => μ)) := by
  refine ⟨(MeasurableEquiv.curry I J A).symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s _
  rw [MeasurableEquiv.map_apply]
  have he : (MeasurableEquiv.curry I J A).symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => Set.pi Set.univ fun j => s (i,j)) := by
    ext x
    simp [Set.mem_pi,Prod.forall,MeasurableEquiv.coe_curry_symm,Function.uncurry]
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  simp_rw [Measure.pi_pi]

theorem additive_transpose :
    MeasurePreserving (fun x : I → J → A => fun j i => x i j)
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ)))
      (Measure.pi (fun _ : J => Measure.pi (fun _ : I => μ))) := by
  have h := (additive_uncurry J I μ).symm.comp
    ((measurePreserving_piCongrLeft (fun _ : J × I => μ) (Equiv.prodComm I J)).comp
      (additive_uncurry I J μ))
  convert h using 1
  funext x j i
  exact (Equiv.piCongrLeft_apply_apply (fun _ => A) (Equiv.prodComm I J)
    (Function.uncurry x) (i,j)).symm

theorem additive_rotate :
    MeasurePreserving (fun x : I → J → J → A => fun j k i => x i j k)
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => Measure.pi (fun _ : J => μ))))
      (Measure.pi (fun _ : J => Measure.pi (fun _ : J => Measure.pi (fun _ : I => μ)))) :=
  (measurePreserving_pi _ _ (fun _ : J => additive_transpose I J μ)).comp
    (additive_transpose I J (Measure.pi fun _ : J => μ))

theorem additive_pi_scale (c : ℝ≥0∞) [SigmaFinite (c • μ)] :
    Measure.pi (fun _ : I => c • μ) = c ^ Fintype.card I • Measure.pi (fun _ : I => μ) := by
  apply Measure.pi_eq
  intro s _
  simp [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,Finset.prod_mul_distrib]

end
end Matrices
