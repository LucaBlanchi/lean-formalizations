module

public import Matrices.BinaryBasis
public import Matrices.SectionFull
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section


namespace Matrices
open Submodule Module Matrix Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_binary_basis [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (hd : finrank ℝ (span ℝ (L : Set E)) = 2) :
    (binaryBases L).Nonempty := by
  let V := span ℝ (L : Set E)
  let f := V.subtype.restrictScalars ℤ
  let M := L.comap f
  have := section_discrete L V
  have hm : M.map f = L := by
    refine le_antisymm (Submodule.map_comap_le _ _) fun x hx => ?_
    exact ⟨⟨x,subset_span hx⟩,hx,rfl⟩
  have hs : span ℝ (M : Set V) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span,Submodule.map_top,range_subtype]
    change span ℝ (M.map f : Set E) = V
    rw [hm]
  obtain ⟨x,y,h,he⟩ := exists_binary_reduced M hs hd
  refine ⟨(x.val,y.val),⟨fun hz => h.nz (Subtype.ext hz),h.strip,h.length⟩,?_⟩
  have hh := congrArg (Submodule.map f) he
  rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton,hm] at hh
  exact hh

noncomputable def binaryArea (u v : E) := sqrt (‖u‖^2 * ‖v‖^2 - inner ℝ u v ^ 2)

theorem binaryArea_sq (u v : E) :
    binaryArea u v ^ 2 = ‖u‖^2 * ‖v‖^2 - inner ℝ u v ^ 2 := by
  apply Real.sq_sqrt
  rw [← mul_pow,← sq_abs (inner ℝ u v)]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _)

theorem binaryArea_gram (u v : E) : (gram ℝ ![u,v]).det = binaryArea u v ^ 2 := by
  rw [binaryArea_sq,det_fin_two]
  simp [gram_apply,real_inner_comm v u,sq]

variable {u v : E}

theorem BinaryReduced.prod_le (h : BinaryReduced u v) : ‖u‖ * ‖v‖ ≤ 2 * binaryArea u v := by
  have hs := pow_le_pow_left₀ (mul_nonneg zero_le_two (abs_nonneg _)) h.strip 2
  rw [mul_pow,sq_abs] at hs
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.length 2) (sq_nonneg ‖u‖)
  apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (show 0 ≤ binaryArea u v from sqrt_nonneg _))
  rw [mul_pow,mul_pow,binaryArea_sq]
  linarith [sq_nonneg (inner ℝ u v)]

theorem BinaryReduced.area_pos (h : BinaryReduced u v) : 0 < binaryArea u v := by
  have hn := norm_pos_iff.mpr h.nz
  exact pos_of_mul_pos_right ((mul_pos hn (hn.trans_le h.length)).trans_le h.prod_le) zero_le_two

theorem BinaryReduced.norm_bounds (h : BinaryReduced u v) {X R : ℝ} (hr : 0 < R)
    (hu : R ≤ ‖u‖) (hx : binaryArea u v ≤ X) :
    R^2 ≤ 2*X ∧ ‖v‖ ≤ 2*X / R := by
  have hh := h.prod_le.trans (mul_le_mul_of_nonneg_left hx zero_le_two)
  refine ⟨?_,(le_div_iff₀ hr).mpr ?_⟩
  · rw [sq]
    exact (mul_le_mul hu (hu.trans h.length) hr.le (norm_nonneg _)).trans hh
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans hh

end Matrices
