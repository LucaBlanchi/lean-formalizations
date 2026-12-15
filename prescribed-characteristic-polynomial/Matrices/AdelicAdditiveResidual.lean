module

public import Matrices.AdelicAdditiveTorus

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {Γ : AddSubgroup E} [Countable Γ] {D : Set E} {μ : Measure E}
    [μ.IsAddLeftInvariant] {f : E → ℝ≥0∞} {r : E →+ E}

def residualSum (μ : Measure E) (D : Set E) (Γ : AddSubgroup E) (r : E →+ E)
    (f : E → ℝ≥0∞) (p : E) :=
  ∫⁻ x in D, ∑' a : Γ, f (a.val + (r x + p)) ∂μ

omit [μ.IsAddLeftInvariant] in
theorem residualSum_measurable (hd : μ D = 1) (hr : Measurable r) (hf : Measurable f) :
    Measurable (residualSum μ D Γ r f) := by
  have hμ : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hd]⟩
  apply Measurable.lintegral_prod_right' (ν := μ.restrict D) (f := fun z : E × E => ∑' a : Γ, f (a.val + (r z.2 + z.1)))
  exact Measurable.tsum (fun a => hf.comp
    (measurable_const.add ((hr.comp measurable_snd).add measurable_fst)))

theorem residualSum_translate (hD : ExactCell Γ D) (hm : MeasurableSet D)
    (hΓ : ∀ a ∈ Γ, r a ∈ Γ) (p t : E) :
    residualSum μ D Γ r f (p + r t) = residualSum μ D Γ r f p := by
  let g (x : E) := ∑' a : Γ, f (a.val + (r x + p))
  have hg (b : Γ) (x : E) : g (b.val + x) = g x := by
    let c : Γ := ⟨r b.val,hΓ _ b.property⟩
    exact (show g (b.val + x) = ∑' a : Γ, f ((Equiv.addRight c a).val + (r x + p)) by
      simp only [g,c,map_add,Equiv.coe_addRight,AddSubgroup.coe_add,add_assoc]).trans
        ((Equiv.addRight c).tsum_eq (fun a => f (a.val + (r x + p))))
  refine Eq.trans ?_ (hD.translate_integral (μ:=μ) hm hg t)
  apply lintegral_congr
  intro x
  simp only [g,map_add,show r t + r x + p = r x + (p + r t) by abel]

theorem residualSum_average (hD : ExactCell Γ D) (hm : MeasurableSet D)
    (hd : μ D = 1) (hr : Measurable r) (hf : Measurable f) (p : E) :
    (∫⁻ t in D, residualSum μ D Γ r f (p+t) ∂μ) = ∫⁻ x, f x ∂μ := by
  have hμ : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hd]⟩
  have ht (x : E) : (∫⁻ t in D, ∑' a : Γ, f (a.val + (r x + (p+t))) ∂μ) =
      ∫⁻ y, f y ∂μ := by
    have H := hD.torus_periodization hm hd hD hm hd (AddMonoidHom.id E) measurable_id
      Function.surjective_id (fun _ h => h) (hf.comp (measurable_const_add (r x + p)))
    simp only [Function.comp_apply, AddMonoidHom.id_apply] at H
    rw [lintegral_add_left_eq_self] at H
    refine Eq.trans ?_ H
    apply lintegral_congr
    intro t
    apply tsum_congr
    intro a
    congr 1
    abel
  unfold residualSum
  rw [lintegral_lintegral_swap (by
    exact (Measurable.tsum (fun a => hf.comp
      (measurable_const.add ((hr.comp measurable_snd).add (measurable_const.add measurable_fst))))).aemeasurable)]
  simp_rw [ht]
  simp [hd]
theorem residualSum_remove {U I : Type*} [MeasurableSpace U] [Countable I]
    (ν : Measure U) [SFinite ν] (hD : ExactCell Γ D) (hm : MeasurableSet D)
    (hd : μ D = 1) (hr : Measurable r) (hΓ : ∀ a ∈ Γ, r a ∈ Γ) (hf : Measurable f)
    (w : I → U → ℝ≥0∞) (p : I → U → E)
    (hw : ∀ i, Measurable (w i)) (hp : ∀ i, Measurable (p i))
    (h : ∀ t : E, ∃ v : U → U,
      (∫⁻ u, ∑' i, w i (v u) * residualSum μ D Γ r f (p i (v u)) ∂ν) =
        ∫⁻ u, ∑' i, w i u * residualSum μ D Γ r f (p i u) ∂ν ∧
      ∀ i u, w i (v u) = w i u ∧ ∃ x, p i (v u) = p i u + t + r x) :
    (∫⁻ u, ∑' i, w i u * residualSum μ D Γ r f (p i u) ∂ν) =
      (∫⁻ u, ∑' i, w i u ∂ν) * ∫⁻ x, f x ∂μ := by
  have hμ : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hd]⟩
  let G := residualSum μ D Γ r f
  have hg : Measurable G := residualSum_measurable hd hr hf
  have ht (t : E) : (∫⁻ u, ∑' i, w i u * G (p i u+t) ∂ν) =
      ∫⁻ u, ∑' i, w i u * G (p i u) ∂ν := by
    obtain ⟨v,hv,he⟩ := h t
    refine Eq.trans ?_ hv
    apply lintegral_congr
    intro u
    apply tsum_congr
    intro i
    obtain ⟨h₁,x,h₂⟩ := he i u
    rw [h₁,h₂,residualSum_translate hD hm hΓ]
  have hu (u : U) : (∫⁻ t in D, ∑' i, w i u * G (p i u+t) ∂μ) =
      (∑' i, w i u) * ∫⁻ x, f x ∂μ := by
    rw [lintegral_tsum (f := fun i t => w i u * G (p i u+t)) (fun i =>
      (measurable_const.mul (hg.comp (measurable_const_add (p i u)))).aemeasurable),
      ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    rw [lintegral_const_mul _ (by exact hg.comp (measurable_const_add _))]
    rw [show (∫⁻ t in D, G (p i u+t) ∂μ) = _ from residualSum_average hD hm hd hr hf (p i u)]
  have he := lintegral_lintegral_swap (μ:=μ.restrict D) (ν:=ν)
    (f:=fun t u => ∑' i, w i u * G (p i u+t))
    (Measurable.tsum (fun i => ((hw i).comp measurable_snd).mul
      (hg.comp (((hp i).comp measurable_snd).add measurable_fst)))).aemeasurable
  simp_rw [ht,hu] at he
  rw [setLIntegral_const,hd,mul_one,lintegral_mul_const _ (Measurable.tsum hw)] at he
  exact he

end
end Matrices
