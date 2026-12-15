module

public import Matrices.MatrixQRIntegral

@[expose] public section


/-! Splitting diagonal log coordinates and measuring the internal shear cube. -/
namespace Matrices
open MeasureTheory Set
open scoped ENNReal

theorem lintegral_logCoordinateSplit {k l : ℕ}
    (f : (Fin k → ℝ) × (Fin l → ℝ) → ℝ≥0∞) :
    (∫⁻ t : Fin (k+l) → ℝ, f (fun i : Fin k => t (i.castAdd l), fun j : Fin l => t (j.natAdd k))) =
      ∫⁻ p, f p := by
  let e := MeasurableEquiv.arrowCongr'
    (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).symm (MeasurableEquiv.refl ℝ)
  let d := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => ℝ)
  have he : MeasurePreserving e :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  have hd : MeasurePreserving d := volume_measurePreserving_sumPiEquivProdPi _
  exact (hd.comp he).lintegral_comp_emb (e.trans d).measurableEmbedding f

private theorem upperCube_eq_pi (k : ℕ) :
    {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2} =
      univ.pi (fun _ : UpperPair k => Icc (-(1/2) : ℝ) (1/2)) := by
  ext u
  simp only [mem_ofPred, mem_pi, mem_univ, true_implies, mem_Icc, abs_le]

theorem upperCube_measurable (k : ℕ) :
    MeasurableSet {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2} := by
  rw [upperCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem volume_upperCube (k : ℕ) :
    volume {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2} = 1 := by
  rw [upperCube_eq_pi, volume_pi_pi]
  apply Finset.prod_eq_one
  intro i _
  rw [Real.volume_Icc]
  norm_num

end Matrices
