module

public import Matrices.CentralizerTameSquare
public import Matrices.CentralizerFiniteIntertwiner
public import Matrices.CentralizerPhysical

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module IsDedekindDomain
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a : ℕ}

theorem finite_tail_divisible {X : ℝ} {m : ℕ} (hm : 0 < m) (hmX : (m:ℝ) ≤ X)
    (x : FinRing K) (hi : x ∈ finInt K)
    (hz : ∀ v ∈ centralizerPlaces K X, x v = 0) :
    ∃ y ∈ finInt K, m • y = x := by
  let ψ := algebraMap K (FinRing K)
  let y := ψ (m:K)⁻¹ * x
  have he : m • y = x := by
    unfold y
    rw [nsmul_eq_mul,←map_natCast ψ,←mul_assoc,← map_mul,mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr hm.ne'),map_one,one_mul]
  refine ⟨y,?_,he⟩
  apply additive_finite_membership.mpr
  intro v
  by_cases hv : v ∈ centralizerPlaces K X
  · have hy : y v = 0 := by
      change ψ (m:K)⁻¹ v * x v = 0
      rw [hz v hv,mul_zero]
    rw [hy]
    exact zero_mem _
  have hmp : m < ringChar (𝓞 K ⧸ v.asIdeal) := by
    exact_mod_cast hmX.trans_lt (not_le.mp (fun h => hv ((mem_centralizerPlaces v X).mpr h)))
  have hh := additive_finite_membership.mp hi v
  rw [←he,nsmul_eq_mul] at hh
  have hc : (m:FinRing K) v = (m:v.adicCompletion K) := map_natCast (finVal v) m
  change (m:FinRing K) v * y v ∈ v.adicCompletionIntegers K at hh
  rw [hc,HeightOneSpectrum.mem_adicCompletionIntegers,map_mul,centralizer_q_unit v hm hmp,one_mul] at hh
  exact (HeightOneSpectrum.mem_adicCompletionIntegers ..).mpr hh

theorem finite_tail_difference {X : ℝ} {m : ℕ} (hm : 0 < m) (hmX : (m:ℝ) ≤ X)
    {Y Z : Rect a a (FinRing K)}
    (hY : Y ∈ centralizerAdditiveTail K a (centralizerPlaces K X))
    (hZ : Z ∈ centralizerAdditiveTail K a (centralizerPlaces K X))
    (he : centralizerFiniteProject K a (centralizerPlaces K X) Y =
          centralizerFiniteProject K a (centralizerPlaces K X) Z) :
    ∃ W : Matrix (Fin a) (Fin a) (FinRing K), W ∈ (integralMatrixMap K a).range ∧
      m • W = Matrix.of Y - Matrix.of Z := by
  have hx (i j : Fin a) : ∀ v ∈ centralizerPlaces K X, (Y i j - Z i j) v = 0 := by
    intro v hv
    exact sub_eq_zero.mpr (congrArg (fun M => M i j) (congrFun he ⟨v,hv⟩))
  have hi (i j : Fin a) : Y i j - Z i j ∈ finInt K := by
    apply additive_finite_membership.mpr
    intro v
    by_cases hv : v ∈ centralizerPlaces K X
    · rw [hx i j v hv]
      exact zero_mem _
    exact sub_mem (hY i j v hv) (hZ i j v hv)
  choose W hw heq using fun i j => finite_tail_divisible hm hmX _ (hi i j) (hx i j)
  exact ⟨Matrix.of W,(finiteIntegral_entries _).mpr hw, Matrix.ext heq⟩

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d : ℕ}

def PhysicalInvariant (m : ℕ) (F : Rect n n RatAdele → ℝ≥0∞) : Prop :=
  ∀ (Y : Rect n n RatAdele) (M : Matrix (Fin n) (Fin n) (FinRing ℚ)),
    M ∈ (integralMatrixMap ℚ n).range →
    F (Y + (fun i j => (0,m • M i j))) = F Y

theorem blockDensity_tame (e : Fin n ≃ Fin a × FiniteIndex K)
    (U : RationalBlockSplit K a a d n n)
    (hu : ∀ X : Rect a a K, U (X,0) =
      restrictEntries (rationalCoords e) (rationalCoords e) X)
    {X : ℝ} {m : ℕ} (hm : 0 < m) (hmX : (m:ℝ) ≤ X)
    {F : Rect n n RatAdele → ℝ≥0∞} (hF : PhysicalInvariant m F) :
    CentralizerTame (centralizerPlaces K X) (blockDensity U F) := by
  intro A Y Z hY hZ hYZ
  obtain ⟨W,hw,heq⟩ := finite_tail_difference hm hmX hY hZ hYZ
  apply lintegral_congr
  intro z
  let w : Rect a a (AdeleRing (𝓞 K) K) × (Fin d → RatAdele) := (fun i j => (0,W i j),0)
  have he : ((fun i j => (A i j,Y i j)),z) =
      (((fun i j => (A i j,Z i j)),z) : Rect a a (AdeleRing (𝓞 K) K) × (Fin d → RatAdele)) + m • w := by
    apply Prod.ext
    · funext i j
      apply Prod.ext
      · change A i j = A i j + m • (0 : InfiniteAdeleRing K)
        simp
      change Y i j = Z i j + m • W i j
      rw [add_comm]
      exact (sub_eq_iff_eq_add.mp (congrArg (fun M => M i j) heq.symm))
    change z = z + m • (0 : Fin d → RatAdele)
    simp
  erw [he,map_add,map_nsmul,show blockLift U w =
    (fun i j => (0,(finiteCoords e).matrix W i j)) from blockLift_finite_intertwiner e U hu W]
  have hw' : m • (fun i j => ((0:ℝ),(finiteCoords e).matrix W i j)) =
      (fun i j => ((0:ℝ),m • (finiteCoords e).matrix W i j)) := by
    funext i j
    apply Prod.ext
    · change m • (0:ℝ) = 0
      simp
    rfl
  rw [hw']
  exact hF _ _ ((finiteMatrix_integral_iff e W).mpr hw)

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {n m : ℕ}

theorem physicalRegion_measurable (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    MeasurableSet (physicalRegion g h T) := by
  have ha : Continuous (physicalReal g h) :=
    (continuous_const.matrix_mul (continuous_matrix fun i j =>
      ((continuous_apply j).comp (continuous_apply i)).fst)).matrix_mul continuous_const
  have hb : Continuous (physicalFinite g h) :=
    (continuous_const.matrix_mul (continuous_matrix fun i j =>
      ((continuous_apply j).comp (continuous_apply i)).snd)).matrix_mul continuous_const
  have hm : MeasurableSet (finInt ℚ : Set (FinRing ℚ)) :=
    (additiveIntegralMap_embedding (𝓞 ℚ) ℚ).isOpen_range.measurableSet
  unfold physicalRegion
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (isClosed_le (ha.matrix_elem i j).abs continuous_const).measurableSet).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      hm.preimage (hb.matrix_elem i j).measurable)

theorem physicalTest_measurable (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    Measurable (physicalTest g h T) :=
  measurable_const.indicator (physicalRegion_measurable g h T)

theorem physicalTest_invariant {g h : LayerGroup n} {q : ℕ}
    (hg : Representative q g) (hh : Representative q h) (T : ℝ) :
    PhysicalInvariant q (physicalTest g h T) := by
  intro Y M hM
  let D : Rect n n RatAdele := fun i j => (0,q • M i j)
  have he : physicalReal g h (Y + D) = physicalReal g h Y := by
    have hz : (fun i j => ((Y+D) i j).1) = fun i j => (Y i j).1 := by
      funext i j
      exact add_zero _
    unfold physicalReal
    rw [hz]
  let Z := (q • g.2.val) * M * h.2.inv
  have hz : Z ∈ (integralMatrixMap ℚ n).range :=
    (integralMatrixMap ℚ n).range.mul_mem ((integralMatrixMap ℚ n).range.mul_mem hg.2.2 hM) hh.2.1
  have hf : physicalFinite g h (Y+D) = physicalFinite g h Y + Z := by
    change g.2.val * ((Matrix.of fun i j => (Y i j).2) + q • M) * h.2.inv = _
    rw [Matrix.mul_add, Matrix.add_mul,Matrix.mul_smul,←Matrix.smul_mul]
    rfl
  have hm : Y+D ∈ physicalRegion g h T ↔ Y ∈ physicalRegion g h T := by
    unfold physicalRegion
    simp only [Set.mem_ofPred_eq,he,hf]
    rw [←finiteIntegral_entries,←finiteIntegral_entries]
    exact and_congr_right (fun _ => (integralMatrixMap ℚ n).range.add_mem_cancel_right hz)
  change physicalTest g h T (Y+D) = physicalTest g h T Y
  simp only [physicalTest,Set.indicator,hm]

end
end Matrices.Prescribed
