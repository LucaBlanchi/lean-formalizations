module
public import Proofs.Detect
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Compactification.StoneCech
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal

variable {Y Ω : Type} [Fintype Y] [Nonempty Y] [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
def sample (u : Y → Ω) (q : Y → ℝ) :=
  Measure.sum (fun i => ENNReal.ofReal (q i / Fintype.card Y) • Measure.dirac (u i))

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω] in theorem sample_prob (u : Y → Ω) {q : Y → ℝ} (p : ∀ i, 0 ≤ q i) (t : 𝔼 i, q i = 1) :
    IsProbabilityMeasure (sample u q) := by
  constructor
  simp only [sample,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one,tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (p i) (by positivity))]
  rw [Fintype.expect_eq_sum_div_card] at t
  simpa only [div_eq_mul_inv,← Finset.sum_mul] using congrArg ENNReal.ofReal t |>.trans ENNReal.ofReal_one

theorem sample_mean (u : Y → Ω) {q : Y → ℝ} (p : ∀ i, 0 ≤ q i) (t : 𝔼 i, q i = 1)
    {f : Ω → ℝ} (c : Continuous f) :
    ∫ x, f x ∂sample u q = 𝔼 i, q i * f (u i) := by
  have := sample_prob u p t
  have h : Integrable f (sample u q) :=
    (BoundedContinuousFunction.mkOfCompact (⟨f,c⟩ : C(Ω,ℝ))).integrable _
  unfold sample at *
  rw [integral_sum_measure h,tsum_fintype,Fintype.expect_eq_sum_div_card,div_eq_mul_inv,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (p i)
    (Nat.cast_nonneg _)),smul_eq_mul]
  ring

variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
abbrev Space (J : Type) (X : ℕ → Type) := Ultrafilter (Σ n, J → X n)
scoped instance borelStone (α : Type) : MeasurableSpace (Ultrafilter α) := borel _
scoped instance stoneBorel (α : Type) : BorelSpace (Ultrafilter α) := ⟨rfl⟩
def point (n : ℕ) (x : J → X n) : Space J X := pure ⟨n,x⟩

def Law (F : Ultrafilter ℕ) (q : ∀ n, (J → X n) → ℝ) (μ : Measure (Space J X)) :=
  ∀ f : Space J X → ℝ, Continuous f →
    Tendsto (fun n => 𝔼 x, q n x * f (point n x)) (F : Filter ℕ) (𝓝 (∫ x, f x ∂μ))

theorem law (F : Ultrafilter ℕ) (q : ∀ n, (J → X n) → ℝ) (p : ∀ n x, 0 ≤ q n x)
    (t : Tendsto (fun n => 𝔼 x, q n x) (F : Filter ℕ) (𝓝 1)) :
    ∃ μ : Measure (Space J X), IsProbabilityMeasure μ ∧ Law F q μ := by
  let Z (n) := 𝔼 x, q n x
  let r (n) (x : J → X n) := if 0 < Z n then q n x / Z n else 1
  have rp (n x) : 0 ≤ r n x := by unfold r; split <;> first | positivity | exact div_nonneg (p _ _) (by positivity)
  have rt (n) : 𝔼 x, r n x = 1 := by
    by_cases h : 0 < Z n
    · simp only [r,ite_eq_left h,div_eq_mul_inv,← Finset.expect_mul]
      exact mul_inv_cancel₀ h.ne'
    simp [r,h]
  let a (n) : ProbabilityMeasure (Space J X) := ⟨_,sample_prob (point n) (rp n) (rt n)⟩
  let μ := (F.map a).lim
  have w : Tendsto a (F : Filter ℕ) (𝓝 μ) := by
    rw [Tendsto,← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim _
  refine ⟨μ,by infer_instance,fun f c => ?_⟩
  have v := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp w
    (BoundedContinuousFunction.mkOfCompact (⟨f,c⟩ : C(Space J X,ℝ)))
  rw [← one_mul (∫ x, f x ∂(μ : Measure _))]
  apply (t.mul v).congr'
  filter_upwards [t.eventually (lt_mem_nhds zero_lt_one)] with n hn
  change Z n * (∫ x, f x ∂sample (point n) (r n)) = _
  rw [sample_mean _ (rp n) (rt n) c,Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  change 0 < Z n at hn
  rw [← mul_assoc,show r n x = _ from ite_eq_left hn,mul_div_cancel₀ _ hn.ne']
end SimplexRemoval.Stone
