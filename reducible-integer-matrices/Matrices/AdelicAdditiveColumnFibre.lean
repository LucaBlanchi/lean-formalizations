module

public import Matrices.AdelicAdditiveColumnEval

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additive_columns_fibre (s : AdelicGL K (n+1))
    (hs : (adelicGLProduct K (n+1) s).2 ∈ IntegralFiniteGL K (n+1))
    (hdet : s.val.det = 1) {f : (Fin (n+1) → InfiniteAdeleRing K) → ℝ≥0∞}
    (hf : Measurable f) :
    additiveFibre (canonicalAdelicHaar K n) (additiveTest (additiveColumns f)) s =
    (adelicSqrtDiscr K)⁻¹ ^ n * f (fun i => (s.val i 0).1) *
      (∫⁻ y, f y ∂additiveArchVector K (n+1)) ^ n := by
  let G (x : Fin (n+1) → InfiniteAdeleRing K) := f ((adelicGLProduct K (n+1) s).1.val *ᵥ x)
  have hG : Measurable G := hf.comp (continuous_const.matrix_mulVec continuous_id).measurable
  let F (Y : Fin n → Fin n → InfiniteAdeleRing K) :=
    ∫⁻ u, additiveColumns G (Fin.cons u Y) ∂additiveArchVector K n
  have hF : Measurable F := by
    apply Measurable.lintegral_prod_right
    apply (additiveColumns_measurable hG).comp
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact measurable_snd
    · exact (measurable_pi_apply _).comp measurable_fst
  unfold additiveFibre
  simp_rw [additive_columns_inner s hs hdet hf]
  change (∫⁻ Y, _ * additiveTest F Y ∂canonicalAdelicHaar K n) = _
  rw [lintegral_const_mul _ (additiveTest_measurable hF),additiveTest_lintegral hF]
  unfold F
  erw [additive_cons_lintegral _ (additiveColumns_measurable hG),additiveColumns_lintegral _ hG]
  rw [show (∫⁻ y, G y ∂Measure.pi (fun _ => additiveArchHaar K)) =
    ∫⁻ y, f y ∂additiveArchVector K (n+1) from additiveArch_preserve s hdet hs hf]

theorem additive_columns_fibre_all (b : Fin (n+1)) (hb : 0 ≠ b)
    (s : AdelicGL K (n+1)) (hdet : s.val.det = 1)
    {f : (Fin (n+1) → InfiniteAdeleRing K) → ℝ≥0∞} (hf : Measurable f) :
    additiveFibre (canonicalAdelicHaar K n) (additiveTest (additiveColumns f)) s =
      if localPrimitive (fun i => (s.val i 0).2) then
        (adelicSqrtDiscr K)⁻¹ ^ n * f (fun i => (s.val i 0).1) *
          (∫⁻ y, f y ∂additiveArchVector K (n+1)) ^ n else 0 := by
  split
  next hp =>
    obtain ⟨t,_,ht,hd,hc,he⟩ := additiveFibre_integral b hb s hdet hp
    rw [he,additive_columns_fibre t ht hd hf]
    simp_rw [hc]
  next hp =>
    exact additiveFibre_nonprimitive _ _ (by intro g hg; simp [additiveTest,hg]) s hp

end
end Matrices
