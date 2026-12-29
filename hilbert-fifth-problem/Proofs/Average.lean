module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical InnerProductSpace Module
open scoped Pointwise ENNReal RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "μ" => (Measure.haar : Measure G)


theorem compact_int {T : G → E →L[ℝ] E} (h : Continuous T)
    (k : ∀ x, IsCompactOperator (T x)) : IsCompactOperator ((∫ x, T x ∂μ) : E →L[ℝ] E) := by
  let V := compactOperator (RingHom.id ℝ) E E
  let f : G → V := fun x => ⟨T x,k x⟩
  have closed : IsClosed (V : Set (E →L[ℝ] E)) := isClosed_setOfPred_isCompactOperator
  let _ : CompleteSpace V := closed.completeSpace_coe
  have i : Integrable f μ :=
    (h.subtype_mk _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := E →L[ℝ] E) V.subtypeL i
  change (∫ x, T x ∂μ) = _ at e
  rw [e]
  exact (∫ x, f x ∂μ).property

def cov (v : G → E) : E →L[ℝ] E := ∫ g, rankOne ℝ (v g) (v g) ∂μ

omit [Group G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
theorem cov_cont {v : G → E} (c : Continuous v) :
    Continuous (fun g => rankOne ℝ (v g) (v g)) :=
  ((rankOne ℝ).continuous.comp c).clm_apply c

theorem cov_compact {v : G → E} (c : Continuous v) : IsCompactOperator (cov v) := by
  refine compact_int (cov_cont c) fun x => ?_
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℝ (v x))).comp_clm _

omit [CompleteSpace E] in theorem cov_apply {v : G → E} (c : Continuous v) (x : E) :
    cov v x = ∫ g, ⟪v g,x⟫ • v g ∂μ := by
  exact ContinuousLinearMap.integral_apply
    ((cov_cont c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) x

theorem cov_form {v : G → E} (c : Continuous v) (x y : E) :
    ⟪x,cov v y⟫ = ∫ g, ⟪v g,y⟫ * ⟪v g,x⟫ ∂μ := by
  rw [cov_apply c]
  have i : Integrable (fun g => ⟪v g,y⟫ • v g) μ :=
    ((c.inner continuous_const).smul c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_inner i]
  simp_rw [real_inner_smul_right,real_inner_comm x]

theorem cov_sym {v : G → E} (c : Continuous v) : (cov v).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪cov v x,y⟫ = ⟪x,cov v y⟫
  rw [real_inner_comm,cov_form c,cov_form c]
  simp_rw [mul_comm (⟪_,x⟫)]

theorem cov_ne {v : G → E} (c : Continuous v) {w : E} (p : ⟪v 1,w⟫ ≠ 0) : cov v w ≠ 0 := by
  have k : Continuous (fun g => ⟪v g,w⟫ * ⟪v g,w⟫) := by fun_prop
  have z := k.integral_pos_of_hasCompactSupport_nonneg_nonzero («μ» := μ)
    (HasCompactSupport.of_compactSpace _) (fun _ => mul_self_nonneg _) (x:=1) (mul_ne_zero p p)
  rw [← cov_form c] at z
  intro e; simp [e] at z
end Gleason
