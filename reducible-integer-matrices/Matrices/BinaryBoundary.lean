module

public import Matrices.BinaryPairs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


namespace Matrices
open MeasureTheory Submodule Filter Module Real
open scoped Topology ENNReal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_ne_of_shift (w : E) (f : E → ℝ) (hf : Continuous f) (c : ℝ)
    (h : ∀ v, {t : ℝ | f (v+t • w) = c}.Finite) :
    ∀ᵐ v ∂volume, f v ≠ c := by
  let p := fun (v : E) (t : ℝ) => f (v+t • w) ≠ c
  have hm : MeasurableSet {z : E × ℝ | p z.1 z.2} :=
    (isOpen_ne_fun (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
      continuous_const).measurableSet
  have hh (v : E) : ∀ᵐ t : ℝ, p v t := by
    rw [ae_iff]
    simpa [p] using (h v).measure_zero (volume : Measure ℝ)
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (p := p) (μ := volume)
    (ν := volume) hm).mp (Eventually.of_forall hh)).exists
  rw [ae_iff] at ht ⊢
  rw [← measure_preimage_add_right volume (t • w)]
  exact ht

theorem ae_inner_ne {u : E} (hu : u ≠ 0) (c : ℝ) :
    ∀ᵐ v ∂volume, inner ℝ u v ≠ c := by
  apply ae_ne_of_shift u _ (by fun_prop)
  intro v
  apply Set.Subsingleton.finite
  intro a ha b hb
  have he : inner ℝ u (v + a • u) = inner ℝ u (v + b • u) :=
    (show inner ℝ u (v+a • u) = c from ha).trans (Eq.symm hb)
  rw [inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  exact mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne' (add_left_cancel he)

theorem ae_binaryArea_ne (hd : 2 ≤ finrank ℝ E) {u : E} (hu : u ≠ 0) (c : ℝ) :
    ∀ᵐ v ∂volume, binaryArea u v ≠ c := by
  have hh := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu] at hh
  have : Nontrivial (ℝ ∙ u)ᗮ := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : (ℝ ∙ u)ᗮ)
  have hn : (w : E) ≠ 0 := fun h => hw (Subtype.ext h)
  have ho : inner ℝ u (w : E) = 0 := w.property _ (mem_span_singleton_self _)
  apply ae_ne_of_shift w.val _ (by unfold binaryArea; fun_prop)
  intro v
  by_cases h : ∃ t : ℝ, binaryArea u (v + t • (w:E)) = c
  · obtain ⟨a,ha⟩ := h
    apply (Set.Finite.insert a (Set.finite_singleton
      (-a - 2*inner ℝ v (w:E) / ‖(w:E)‖^2))).subset
    intro b hb
    have he := congrArg (fun x : ℝ => x^2) (ha.trans (Eq.symm hb))
    simp only [binaryArea_sq,inner_add_right,real_inner_smul_right,ho,mul_zero,
      add_zero,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
    have hx : (a-b)*((a+b)*‖(w:E)‖^2+2*inner ℝ v (w:E)) = 0 := by
      apply mul_left_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
      rw [mul_zero]
      linarith
    rcases mul_eq_zero.mp hx with h₁|h₂
    · exact .inl (sub_eq_zero.mp h₁).symm
    · right
      change b = _
      have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
      field_simp
      linarith
  · exact (Set.finite_empty : (∅ : Set ℝ).Finite).subset (fun t ht => (h ⟨t,ht⟩).elim)

end
end Matrices
