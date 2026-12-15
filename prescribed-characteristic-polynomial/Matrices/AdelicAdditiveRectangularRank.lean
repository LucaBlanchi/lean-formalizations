module

public import Matrices.AdelicAdditiveRectangular
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] {n a : ℕ}

theorem rationalFrame_rank (M : Matrix (Fin n) (Fin a) K) :
    (∃ L, L * M = (1 : Matrix (Fin a) (Fin a) K)) ↔ M.rank = a := by
  have he : Function.Injective M.mulVec ↔ M.rank = a := by
    rw [Matrix.mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,
      Matrix.rank_eq_finrank_span_cols,Fintype.card_fin,Set.finrank,eq_comm]
  rw [← he]
  constructor
  · rintro ⟨L,hL⟩ x y h
    have hh := congrArg L.mulVec h
    simpa [Matrix.mulVec_mulVec,hL] using hh
  · intro h
    obtain ⟨L,hL⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
    refine ⟨LinearMap.toMatrix' L,Matrix.mulVec_injective ?_⟩
    funext x
    rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,Matrix.one_mulVec]
    exact DFunLike.congr_fun hL x

variable [NumberField K]

theorem rectangularSum_measurable {f : RectAdelic K n a → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun z : AdelicGL K n × AdelicGL K a => rectangularSum z.1 z.2 f) := by
  unfold rectangularSum
  refine ((adelicImageVolume_measurable.comp measurable_fst).pow_const _ |>.mul
    ((adelicImageVolume_measurable.comp measurable_snd).inv.pow_const _)).mul ?_
  apply Measurable.tsum
  intro M
  apply hf.comp
  apply Measurable.of_eval_matrix
  intro i j
  have ht : Continuous (fun z : AdelicGL K n × AdelicGL K a => z.1.val *
      M.val.map (algebraMap K (AdeleRing (𝓞 K) K)) * z.2.inv) :=
    ((Units.continuous_val.comp continuous_fst).matrix_mul continuous_const).matrix_mul
      (Units.continuous_val.comp continuous_snd.inv)
  exact (ht.matrix_elem i j).measurable

end
end Matrices
