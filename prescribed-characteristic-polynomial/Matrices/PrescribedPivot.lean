module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace Matrices.Prescribed
open Matrix

/-- Cramer's rule gives bounded normalized rows when the selected minor is maximal. -/
theorem normalized_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix (ι) (ι) ℝ)
    (b : ι → ℝ) (hh : H.det ≠ 0)
    (hb : ∀ i, ‖(H.updateRow i b).det‖ ≤ ‖H.det‖) :
    ∀ i, ‖(b ᵥ* H⁻¹) i‖ ≤ 1 := by
  intro i
  have he := congrFun (H.det_smul_inv_vecMul_eq_cramer_transpose b (isUnit_iff_ne_zero.mpr hh)) i
  have hn := congrArg norm he
  have ht : (cramer Hᵀ b) i = (H.updateRow i b).det := by
    rw [cramer_apply, updateCol_transpose, det_transpose]
  rw [ht] at hn
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul] at hn
  have hp : 0 < ‖H.det‖ := norm_pos_iff.mpr hh
  have h := hb i
  rw [← hn] at h
  nlinarith

end Matrices.Prescribed

namespace Matrices.Prescribed
open Matrix Finset

/-- A largest nonzero row minor puts every remaining normalized row in the unit polydisc. -/
theorem exists_maximal_row_chart {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Type*} [Fintype r] (M : Matrix r (ι) ℝ)
    (hr : ∃ f : ι → r, (M.submatrix f id).det ≠ 0) :
    ∃ f : ι → r, (M.submatrix f id).det ≠ 0 ∧
      ∀ j i, ‖(M j ᵥ* (M.submatrix f id)⁻¹) i‖ ≤ 1 := by
  classical
  obtain ⟨f₀,hf₀⟩ := hr
  have hn : (Finset.univ : Finset (ι → r)).Nonempty := ⟨f₀, mem_univ _⟩
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image Finset.univ
    (fun f : ι → r => ‖(M.submatrix f id).det‖) hn
  have hpos : 0 < ‖(M.submatrix f id).det‖ :=
    (norm_pos_iff.mpr hf₀).trans_le (hm f₀ (mem_univ _))
  refine ⟨f,norm_pos_iff.mp hpos,fun j => normalized_row_bound _ _ (norm_pos_iff.mp hpos) ?_⟩
  intro i
  have he : (M.submatrix f id).updateRow i (M j) =
      M.submatrix (Function.update f i j) id := by
    ext k l
    by_cases h : k=i
    · subst k; simp
    · simp [Matrix.updateRow_apply, h]
  rw [he]
  exact hm _ (mem_univ _)

end Matrices.Prescribed

namespace Matrices.Prescribed
open Matrix Module Submodule

/-- A spanning family of rows contains a nonsingular square row minor. -/
theorem exists_nonsingular_row_minor {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Type*} [Fintype r] (M : Matrix r (ι) ℝ)
    (hs : ⊤ ≤ span ℝ (Set.range M)) :
    ∃ f : ι → r, (M.submatrix f id).det ≠ 0 := by
  classical
  let b := Basis.ofSpan hs
  let c := b.reindex (b.indexEquiv (Pi.basisFun ℝ (ι)))
  have hc : Set.range c ⊆ Set.range M := by
    intro z hz
    obtain ⟨i,rfl⟩ := hz
    apply Basis.ofSpan_subset hs
    exact ⟨(b.indexEquiv (Pi.basisFun ℝ (ι))).symm i, by simp [c, b]⟩
  choose f hf using fun i : ι => hc (Set.mem_range_self i)
  have hrows : (M.submatrix f id) = fun i => c i := by
    ext i j
    exact congrFun (hf i) j
  refine ⟨f, ?_⟩
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, Matrix.linearIndependent_rows_iff_isUnit.symm]
  change LinearIndependent ℝ (fun i j => M (f i) j)
  have he : (fun i j => M (f i) j) = c := by
    funext i; exact hf i
  rw [he]
  exact c.linearIndependent

end Matrices.Prescribed

namespace Matrices.Prescribed
open Matrix Submodule

/-- A left inverse gives the spanning condition for the chart selection. -/
theorem span_rows_of_left_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Type*} [Fintype r] (M : Matrix r (ι) ℝ)
    (P : Matrix (ι) r ℝ) (h : P * M = 1) :
    ⊤ ≤ span ℝ (Set.range M) := by
  intro v _
  have he : v = (v ᵥ* P) ᵥ* M := by rw [vecMul_vecMul, h, vecMul_one]
  rw [he]
  have hx : (v ᵥ* P) ᵥ* M = ∑ j, ((v ᵥ* P) j) • M j := by
    ext k
    simp [Matrix.vecMul, dotProduct, mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j)))

end Matrices.Prescribed

namespace Matrices.Prescribed
open Matrix

/-- The selected chart exists for every real frame with a left inverse. -/
theorem bounded_row_chart_of_left_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Type*} [Fintype r] (M : Matrix r (ι) ℝ)
    (P : Matrix (ι) r ℝ) (h : P * M = 1) :
    ∃ f : ι → r, (M.submatrix f id).det ≠ 0 ∧
      ∀ j i, ‖(M j ᵥ* (M.submatrix f id)⁻¹) i‖ ≤ 1 :=
  exists_maximal_row_chart M (exists_nonsingular_row_minor M (span_rows_of_left_inverse M P h))

end Matrices.Prescribed

namespace Matrices.Prescribed
open Matrix

/-- A nonzero selected minor cannot repeat a row. -/
theorem row_minor_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Type*} (M : Matrix r (ι) ℝ)
    {f : ι → r} (hf : (M.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro i j he
  by_contra hij
  apply hf
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [Matrix.submatrix_apply, he]

end Matrices.Prescribed

namespace Matrices.Prescribed
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem extend_rows_sum (f : ι → ι ⊕ κ) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (ι ⊕ κ),∀ i,e (Sum.inl i) = f i := by
  classical
  let L : ι → ι ⊕ κ := Sum.inl
  let g := Equiv.ofInjective L Sum.inl_injective
  let q := g.symm.trans (Equiv.ofInjective f hf)
  refine ⟨q.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem q _ (show Sum.inl i ∈ Set.range L from ⟨i,rfl⟩)]
  change ((Equiv.ofInjective f hf) (g.symm (g i))).val = f i
  rw [g.symm_apply_apply]
  rfl

theorem real_pivot (G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hg : G.det ≠ 0) :
    ∃ e : Equiv.Perm (ι ⊕ κ),
      let A := G.submatrix e id
      A.toBlocks₁₁.det ≠ 0 ∧ ∀ j i, |(A.toBlocks₂₁*A.toBlocks₁₁⁻¹) j i| ≤ 1 := by
  let M := G.toCols₁
  let P := (G⁻¹).toRows₁
  have he : P*M = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ (Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hg))
    exact h.trans (by rw [← Matrix.fromBlocks_one]; rfl)
  obtain ⟨f,hf,hb⟩ := bounded_row_chart_of_left_inverse M P he
  obtain ⟨e,he⟩ := extend_rows_sum (κ := κ) f (row_minor_injective M hf)
  refine ⟨e,?_⟩
  have h₁ : (G.submatrix e id).toBlocks₁₁ = M.submatrix f id := by
    ext i j
    change G (e (Sum.inl i)) (Sum.inl j) = G (f i) (Sum.inl j)
    rw [he]
  dsimp only
  rw [h₁]
  exact ⟨hf,fun j i => hb (e (Sum.inr j)) i⟩

end Matrices.Prescribed
