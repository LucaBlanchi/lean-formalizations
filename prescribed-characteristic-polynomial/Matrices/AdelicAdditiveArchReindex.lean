module

public import Matrices.AdelicAdditiveArchDensity
public import Matrices.AdelicAdditiveJoin

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix Prescribed
open scoped Classical ENNReal
noncomputable section

attribute [-instance] realPlaces_fintype complexPlaces_fintype

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additive_rotate_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (I J L : Type*) [Fintype I] [Fintype J] [Fintype L] (μ : Measure A) (ν : Measure B)
    [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving (Prod.map (fun x : I → L → L → A => fun i j k => x k i j)
      (fun x : J → L → L → B => fun i j k => x k i j))
      ((Measure.pi (fun _ : I => additiveGrid L L μ)).prod (Measure.pi (fun _ : J => additiveGrid L L ν)))
      ((additiveGrid L L (Measure.pi (fun _ : I => μ))).prod (additiveGrid L L (Measure.pi (fun _ : J => ν)))) :=
  (additive_rotate I L μ).prod (additive_rotate J L ν)

def additiveArchAssemble (x : ArchEntryData K n) (i j : Fin n) : InfiniteAdeleRing K :=
  (additiveInfinityHomeomorph K).symm (fun σ => x.1 σ i j,fun τ => x.2 τ i j)

theorem additiveArchAssemble_preserving (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurePreserving additiveArchAssemble (archEntryVolume K n)
      (additiveGrid (Fin n) (Fin n) (additiveArchHaar K)) := by
  let e := (additiveInfinityHomeomorph K).symm
  have he : MeasurePreserving e volume (Measure.map e volume) := ⟨e.continuous.measurable,rfl⟩
  have hs : SigmaFinite (Measure.map e volume) := e.measurableEmbedding.sigmaFinite_map
  have h := (additive_join (Fin n) (Fin n) (volume : Measure (RealPlaces K → ℝ))
    (volume : Measure (ComplexPlaces K → ℂ)) he).comp
      (additive_rotate_prod (RealPlaces K) (ComplexPlaces K) (Fin n) (volume : Measure ℝ) (volume : Measure ℂ))
  have ht := additive_scaled_sigmaFinite (volume : Measure (Fin n → Fin n → ℂ))
    ((2:ℝ≥0∞)^(n*n)) (by finiteness)
  have hc : SigmaFinite (complexVol n) := inferInstanceAs (SigmaFinite (volume : Measure (Fin n → Fin n → ℂ)))
  have htc : SigmaFinite ((2:ℝ≥0∞)^(n*n) • complexVol n) := ht
  unfold archEntryVolume additiveArchHaar
  rw [show realPlaces_fintype K = (inferInstance : Fintype (RealPlaces K)) from Subsingleton.elim _ _,
    show complexPlaces_fintype K = (inferInstance : Fintype (ComplexPlaces K)) from Subsingleton.elim _ _]
  rw [additive_pi_scale,Measure.prod_smul_right,additive_grid_scale _ _ _ _ (by finiteness),
    Fintype.card_fin,← pow_mul,← pow_mul,Nat.mul_comm (n*n)]
  refine ⟨h.measurable,?_⟩
  rw [Measure.map_smul _ (show Measurable (additiveArchAssemble (K:=K) (n:=n)) from h.measurable).aemeasurable]
  exact congrArg (_ • ·) h.map_eq

end
end Matrices
