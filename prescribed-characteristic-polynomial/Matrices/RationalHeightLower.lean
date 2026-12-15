module

public import Matrices.RationalHeight
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section


namespace Matrices
open Module Submodule

/-- The Gram determinant is the squared product of the orthogonal lengths. -/
theorem ReducedFrame.det_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {v w : Fin k → E} {u : Fin k → Fin k → ℝ}
    (h : ReducedFrame v w u) (hd : finrank ℝ E = k) :
    (Matrix.gram ℝ v).det = (∏ i, ‖w i‖) ^ 2 := by
  have hcard : Fintype.card (Fin k) = finrank ℝ E := (Fintype.card_fin k).trans hd.symm
  let e := OrthonormalBasis.mk h.orthonormal_columns
    (h.orthonormal_columns.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have he (i : Fin k) : e i = ‖w i‖⁻¹ • w i := by simp [e]
  have hm : (Matrix.of fun i j => e.repr (v j) i) = e.toBasis.toMatrix v := by
    ext i j
    rw [Matrix.of_apply, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [Matrix.gram_eq_conjTranspose_mul e v, hm, Matrix.det_mul, Matrix.det_conjTranspose,
    star_trivial, ← Basis.det_apply, h.normalized_det e he, sq]

variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))

theorem rationalHeight_sq_eq_gram {k : ℕ} {v w : Fin k → euclideanSpan P}
    {u : Fin k → Fin k → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hd : finrank ℚ P = k) (hs : span ℤ (Set.range v) = euclideanSection P) :
    rationalHeight P ^ 2 = (Matrix.gram ℝ v).det := by
  rw [rationalHeight_eq P h hv hd hs, h.det_gram ((euclideanSpan_finrank P).trans hd)]

theorem euclideanSection_integral {x : euclideanSpan P} (hx : x ∈ euclideanSection P) :
    ∃ z : Fin n → ℤ, ∀ i, (x.val i : ℝ) = (z i : ℝ) := by
  obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp
    (show euclideanCoordinates n x.val ∈ realIntegerLattice n from hx)
  exact ⟨z,fun i => (congrFun hz i).symm.trans (castRealVec_apply z i)⟩

theorem integral_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → euclideanSpan P}
    (hv : ∀ i, v i ∈ euclideanSection P) :
    ∃ d : ℤ, (Matrix.gram ℝ v).det = (d : ℝ) := by
  choose z hz using fun i => euclideanSection_integral P (hv i)
  let A : Matrix ι ι ℤ := Matrix.of fun i j => ∑ k, z j k * z i k
  refine ⟨A.det, ?_⟩
  rw [Int.cast_det]
  congr 1
  ext i j
  change inner ℝ (v i).val (v j).val = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, hz, A]

/-- Every square height is a positive integer. -/
theorem rationalHeight_sq_integer : ∃ d : ℤ, 0 < d ∧ rationalHeight P ^ 2 = (d : ℝ) := by
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  obtain ⟨d,hd⟩ := integral_gram_det P (v := v) (fun i => by
    rw [← hs]; exact subset_span (Set.mem_range_self i))
  have he := (rationalHeight_sq_eq_gram P h hv rfl hs).trans hd
  refine ⟨d, Int.cast_pos (R := ℝ) |>.mp ?_, he⟩
  rw [← he]
  exact pow_pos (rationalHeight_pos P) _

theorem one_le_rationalHeight : 1 ≤ rationalHeight P := by
  obtain ⟨d, hd, he⟩ := rationalHeight_sq_integer P
  apply le_of_sq_le_sq _ (rationalHeight_pos P).le
  rw [he, one_pow]
  exact_mod_cast (show (1 : ℤ) ≤ d from hd)

end Matrices
