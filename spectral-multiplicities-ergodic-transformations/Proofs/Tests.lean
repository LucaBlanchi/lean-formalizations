module

public import Proofs.Powers
public import Mathlib.MeasureTheory.Integral.Regular

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical MeasureTheory Measure Set

def passes (μ ν : Measure Torus) (ε : ℝ) :=
  ∃ f : C(Torus, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
    (∫ x, 1 - f x ∂μ) + (∫ x, f x ∂ν) < ε

section
variable {μ ν : Measure Torus} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma cint (f : Torus → ℝ) (hf : Continuous f) (μ : Measure Torus) [IsFiniteMeasure μ] :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma open_bound {U : Set Torus} (hU : IsOpen U) {f : Torus → ℝ}
    (hf : Continuous f) (h1 : ∀ x, f x ≤ 1) (hz : ∀ x ∉ U, f x = 0) :
    (∫ x, f x ∂μ) ≤ μ.real U := by
  rw [← integral_indicator_one hU.measurableSet]
  apply integral_mono (cint _ hf _) ((integrable_const (1 : ℝ)).indicator hU.measurableSet)
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact h1 x
  · rw [indicator_of_notMem hx]
    exact (hz _ hx).le

lemma passes_of_singular (hs : μ ⟂ₘ ν) {ε : ℝ} (hε : 0 < ε) : passes μ ν ε := by
  obtain ⟨s, _, hμ, hν⟩ := hs
  have he := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨U, hU, hoU, hu⟩ := s.exists_isOpen_lt_of_lt _ (hμ ▸ he : μ s < _)
  obtain ⟨V, hV, hoV, hv⟩ := sᶜ.exists_isOpen_lt_of_lt _ (hν ▸ he : ν sᶜ < _)
  have hd : Disjoint Vᶜ Uᶜ := Set.disjoint_left.mpr fun x hx hy => hx (hV (fun h => hy (hU h)))
  obtain ⟨f, hf0, hf1, hf⟩ :=
    exists_continuous_zero_one_of_isClosed hoV.isClosed_compl hoU.isClosed_compl hd
  refine ⟨f, hf, ?_⟩
  have h₁ : (∫ x, 1 - f x ∂μ) ≤ μ.real U :=
    open_bound hoU (continuous_const.sub f.continuous) (fun x => sub_le_self _ (hf x).1)
      (fun x hx => sub_eq_zero.mpr (hf1 hx).symm)
  have h₂ : (∫ x, f x ∂ν) ≤ ν.real V :=
    open_bound hoV f.continuous (fun x => (hf x).2) (fun _ hx => hf0 hx)
  have h₃ : μ.real U < ε/2 := ENNReal.toReal_lt_of_lt_ofReal hu
  have h₄ : ν.real V < ε/2 := ENNReal.toReal_lt_of_lt_ofReal hv
  exact (add_lt_add (h₁.trans_lt h₃) (h₂.trans_lt h₄)).trans_eq (add_halves ε)

lemma singular_of_passes (h : ∀ ε : ℝ, 0 < ε → passes μ ν ε) : μ ⟂ₘ ν := by
  rw [mutuallySingular_iff_disjoint]
  intro γ hμ hν
  let _ := isFiniteMeasure_of_le μ hμ
  have he : γ.real univ = 0 := by
    by_contra hn
    obtain ⟨f, hf, hsmall⟩ := h _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
    have h₁ : (∫ x, 1 - f x ∂γ) ≤ (∫ x, 1 - f x ∂μ) :=
      integral_mono_measure hμ (Filter.Eventually.of_forall fun x => sub_nonneg.mpr (hf x).2)
        (cint (fun x => 1 - f x) (continuous_const.sub f.continuous) _)
    have h₂ : (∫ x, f x ∂γ) ≤ (∫ x, f x ∂ν) :=
      integral_mono_measure hν (Filter.Eventually.of_forall fun x => (hf x).1)
        (cint _ f.continuous _)
    have hlt := (add_le_add h₁ h₂).trans_lt hsmall
    rw [integral_sub (integrable_const _) (cint _ f.continuous _), sub_add_cancel,
        integral_const, smul_eq_mul, mul_one] at hlt
    exact (lt_irrefl _ hlt)
  have hz := (measureReal_eq_zero_iff (μ := γ) (s := univ)).mp he
  exact show γ ≤ 0 from fun s => 
    (measure_mono_null (subset_univ s) hz).le

lemma passes_perturbed (hs : μ ⟂ₘ ν) (a b : Measure Torus)
    [IsFiniteMeasure a] [IsFiniteMeasure b] {ε : ℝ}
    (he : a.real univ + b.real univ < ε) : passes (μ+a) (ν+b) ε := by
  obtain ⟨f, hf, hsmall⟩ := passes_of_singular hs (sub_pos.mpr he)
  refine ⟨f, hf, ?_⟩
  have h₁ : (∫ x, 1 - f x ∂a) ≤ a.real univ :=
    open_bound isOpen_univ (continuous_const.sub f.continuous)
      (fun x => sub_le_self _ (hf x).1) (by simp)
  have h₂ : (∫ x, f x ∂b) ≤ b.real univ :=
    open_bound isOpen_univ f.continuous (fun x => (hf x).2) (by simp)
  rw [integral_add_measure (cint (fun x => 1 - f x) (continuous_const.sub f.continuous) _)
    (cint (fun x => 1 - f x) (continuous_const.sub f.continuous) _),
    integral_add_measure (cint _ f.continuous _) (cint _ f.continuous _)]
  linarith

end
end SpectralMultiplicity
