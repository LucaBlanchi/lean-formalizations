module
public import Proofs.Raj.Law

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
lemma approx_word {e : ℝ} {f : Shift → ℂ} (hf : Integrable f μ) (he : 0 < e) :
    ∃ g ∈ Submodule.span ℂ (Set.range value),
      (∫ x, ‖f x - g x‖ ∂μ) < e := by
  let L := ContinuousMap.toLp (E:=ℂ) 1 μ ℂ
  let A := Submodule.span ℂ (Set.range value)
  have top : (A.map L.toLinearMap).topologicalClosure = ⊤ :=
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (by simp : (1:ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule
      Word.dense
  have H : hf.toL1 f ∈ (A.map L.toLinearMap).topologicalClosure := by rw [top]; trivial
  obtain ⟨y,⟨g,hg,rfl⟩,h⟩ := Metric.mem_closure_iff.mp H e he
  refine ⟨g,hg,?_⟩
  change dist (hf.toL1 f) (L g) < e at h
  rw [dist_eq_norm,L1.norm_eq_integral_norm] at h
  apply lt_of_eq_of_lt _ h
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toL1 f) (L g),hf.coeFn_toL1,
    ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℂ) μ g] with x hx hx' hx''
  change _ = ‖(hf.toL1 f - L g) x‖
  rw [hx,Pi.sub_apply,hx', show L g x = g x from hx'']


lemma test_limit {T : ℕ → Shift → Shift} (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (w : ℕ → Shift → ℂ) (hw : ∀ n, Measurable (w n)) (hb : ∀ n x, ‖w n x‖ ≤ 1)
    (h : ∀ a : Word, Tendsto (fun n => ∫ x, a.value (T n x)*w n x ∂μ) atTop (𝓝 0))
    {S : Set Shift} (hs : MeasurableSet S) :
    Tendsto (fun n => ∫ x, S.indicator (fun _ => (1:ℂ)) (T n x) * w n x ∂μ) atTop (𝓝 0) := by
  have int {f : Shift → ℂ} (hf : Integrable f μ) (n : ℕ) :
      Integrable (fun x => f (T n x)*w n x) μ :=
    ((ht n).integrable_comp_of_integrable hf).norm.mono'
      ((((ht n).integrable_comp_of_integrable hf).aestronglyMeasurable.mul
        (hw n).aestronglyMeasurable)) (ae_of_all _ fun x => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _))
  have ok (f : C(Shift,ℂ)) (hf : f ∈ Submodule.span ℂ (Set.range value)) :
      Tendsto (fun n => ∫ x, f (T n x) * w n x ∂μ) atTop (𝓝 0) := by
    induction hf using Submodule.span_induction with
    | mem f h' => obtain ⟨a,rfl⟩ := h'; exact h a
    | zero => simp
    | add f g _ _ h1 h2 =>
      simp only [ContinuousMap.add_apply,add_mul,integral_add (int (ci _ f) _) (int (ci _ g) _)]
      simpa using h1.add h2
    | smul a f _ h1 =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
      simpa using h1.const_mul a
  let f := S.indicator (fun _ => (1:ℂ))
  have hi : Integrable f μ := (integrable_const _).indicator hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_order.mpr
  refine ⟨fun z hz => Eventually.of_forall fun _ => hz.trans_le (norm_nonneg _),?_⟩
  intro z hz
  obtain ⟨g,hg,e⟩ := approx_word hi (half_pos hz)
  have lim := (tendsto_zero_iff_norm_tendsto_zero.mp (ok g hg)).eventually
    (gt_mem_nhds (half_pos hz))
  filter_upwards [lim] with n hn
  let a := fun x => f (T n x) * w n x
  let b := fun x => g (T n x) * w n x
  have est : ‖(∫ x, a x ∂μ) - ∫ x, b x ∂μ‖ < z/2 := by
    rw [← integral_sub (int hi n) (int (ci _ _) n)]
    apply (norm_integral_le_integral_norm _).trans_lt
    have q : (∫ x, ‖f (T n x) - g (T n x)‖ ∂μ) = ∫ x, ‖f x - g x‖ ∂μ := by
      have u : AEStronglyMeasurable (fun x => ‖f x - g x‖) (μ.map (T n)) := by
        rw [(ht n).map_eq]; exact (hi.sub (ci _ g)).norm.aestronglyMeasurable
      rw [← integral_map (ht n).measurable.aemeasurable u,(ht n).map_eq]
    rw [← q] at e
    apply lt_of_le_of_lt _ e
    apply integral_mono ((int hi n).sub (int (ci _ g) n)).norm
      ((ht n).integrable_comp_of_integrable (hi.sub (ci _ g)).norm)
    intro x
    simp only [Pi.sub_apply,Function.comp_apply,← sub_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _)
  change ‖∫ x, a x ∂μ‖ < z
  change ‖∫ x, b x ∂μ‖ < _ at hn
  linarith [norm_sub_norm_le (∫ x, a x ∂μ) (∫ x, b x ∂μ)]

end SpectralMultiplicity.Raj
