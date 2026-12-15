module

public import Matrices.AdelicAdditiveFrameMatrix
public import Matrices.AdelicAdditivePhysicalGL

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {n m : ℕ}

def physicalInterval (T : ℝ) : Set RatA := ratSplit ⁻¹' (Set.Icc (-T) T ×ˢ (finInt ℚ : Set (FinRing ℚ)))

theorem physicalInterval_measurable (T : ℝ) : MeasurableSet (physicalInterval T) :=
  (measurableSet_Icc.prod
    (additiveIntegralMap_embedding (𝓞 ℚ) ℚ).isOpen_range.measurableSet).preimage
      ratSplit_preserving.measurable

theorem physicalInterval_mass (T : ℝ) :
    additiveAdeleHaar (𝓞 ℚ) ℚ (physicalInterval T) = ENNReal.ofReal (2*T) := by
  have hm : MeasurableSet (Set.Icc (-T) T ×ˢ (finInt ℚ : Set (FinRing ℚ))) :=
    measurableSet_Icc.prod (additiveIntegralMap_embedding (𝓞 ℚ) ℚ).isOpen_range.measurableSet
  rw [physicalInterval,ratSplit_preserving.measure_preimage hm.nullMeasurableSet,
    Measure.prod_prod,Real.volume_Icc,sub_neg_eq_add,← two_mul,
    show additiveFiniteHaar (𝓞 ℚ) ℚ (finInt ℚ : Set (FinRing ℚ)) = 1 from
      additiveFiniteHaar_integral (𝓞 ℚ) ℚ,mul_one]

def physicalBox (n m : ℕ) (T : ℝ) : Set (RectAdelic ℚ n m) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => physicalInterval T

theorem physicalBox_measurable (n m : ℕ) (T : ℝ) : MeasurableSet (physicalBox n m T) :=
  MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => physicalInterval_measurable T

theorem physicalBox_mass (n m : ℕ) (T : ℝ) :
    rectHaar ℚ n m (physicalBox n m T) = ENNReal.ofReal (2*T)^(n*m) := by
  change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => additiveAdeleHaar (𝓞 ℚ) ℚ)))
    (Set.univ.pi (fun _ => Set.univ.pi (fun _ => physicalInterval T))) = _
  rw [Measure.pi_pi]
  simp only [Measure.pi_pi,physicalInterval_mass,Finset.prod_const, Finset.card_univ,Fintype.card_fin]
  rw [← pow_mul,Nat.mul_comm]

def physicalSplit (Y : RectAdelic ℚ n m) : Rect n m RatAdele := fun i j => ratSplit (Y i j)

theorem physicalSplit_preserving (n m : ℕ) :
    MeasurePreserving (physicalSplit (n:=n) (m:=m)) (rectHaar ℚ n m)
      (additiveGrid (Fin n) (Fin m) ratAdeleHaar) := by
  exact measurePreserving_pi _ _ (fun _ : Fin n =>
    measurePreserving_pi _ _ (fun _ : Fin m => ratSplit_preserving))

theorem physicalTest_split (g : LayerGroup n) (h : LayerGroup m) (T : ℝ)
    (Y : RectAdelic ℚ n m) :
    physicalTest g h T (physicalSplit Y) = (physicalBox n m T).indicator
      (fun _ => (1:ℝ≥0∞)) ((physicalGL g).val * Y * (physicalGL h).inv) := by
  have he : physicalReal g h (physicalSplit Y) =
      ((physicalGL g).val * Y * (physicalGL h).inv).map ratArch := by
    rw [Matrix.map_mul,Matrix.map_mul]
    have h₁ : (physicalGL g).val.map ratArch = g.1.val := by
      ext i j; exact ratInfinity.apply_symm_apply _
    have h₂ : (physicalGL h).inv.map ratArch = h.1.inv := by
      ext i j; exact ratInfinity.apply_symm_apply _
    rw [h₁,h₂]
    rfl
  have hf : physicalFinite g h (physicalSplit Y) =
      ((physicalGL g).val * Y * (physicalGL h).inv).map ratFinite := by
    rw [Matrix.map_mul,Matrix.map_mul]
    rfl
  have hi : physicalSplit Y ∈ physicalRegion g h T ↔
      (physicalGL g).val * Y * (physicalGL h).inv ∈ physicalBox n m T := by
    rw [physicalRegion, Set.mem_ofPred, he, hf]
    constructor
    · intro hyp i _ j _
      exact ⟨abs_le.mp (hyp.1 i j),hyp.2 i j⟩
    · intro hyp
      exact ⟨fun i j => abs_le.mpr (hyp i trivial j trivial).1,fun i j => (hyp i trivial j trivial).2⟩
  by_cases hy : physicalSplit Y ∈ physicalRegion g h T
  · rw [physicalTest,Set.indicator_of_mem hy,Set.indicator_of_mem (hi.mp hy)]
  · rw [physicalTest,Set.indicator_of_notMem hy,Set.indicator_of_notMem (mt hi.mpr hy)]

end
end Matrices.Prescribed
