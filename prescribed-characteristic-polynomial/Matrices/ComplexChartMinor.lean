module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Matrices
open Matrix

/-- Cramer's rule gives bounded normalized rows when the selected minor is maximal. -/
theorem normalized_row_bound {a : ℕ} (H : Matrix (Fin a) (Fin a) ℂ)
    (b : Fin a → ℂ) (hh : H.det ≠ 0)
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

end Matrices

namespace Matrices
open Matrix Finset

/-- A largest nonzero row minor puts every remaining normalized row in the unit polydisc. -/
theorem exists_maximal_row_chart {a : ℕ} {r : Type*} [Fintype r] (M : Matrix r (Fin a) ℂ)
    (hr : ∃ f : Fin a → r, (M.submatrix f id).det ≠ 0) :
    ∃ f : Fin a → r, (M.submatrix f id).det ≠ 0 ∧
      ∀ j i, ‖(M j ᵥ* (M.submatrix f id)⁻¹) i‖ ≤ 1 := by
  classical
  obtain ⟨f₀,hf₀⟩ := hr
  have hn : (Finset.univ : Finset (Fin a → r)).Nonempty := ⟨f₀, mem_univ _⟩
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image Finset.univ
    (fun f : Fin a → r => ‖(M.submatrix f id).det‖) hn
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

end Matrices

namespace Matrices
open Matrix Module Submodule

/-- A spanning family of rows contains a nonsingular square row minor. -/
theorem exists_nonsingular_row_minor {a : ℕ} {r : Type*} [Fintype r] (M : Matrix r (Fin a) ℂ)
    (hs : ⊤ ≤ span ℂ (Set.range M)) :
    ∃ f : Fin a → r, (M.submatrix f id).det ≠ 0 := by
  classical
  let b := Basis.ofSpan hs
  let c := b.reindex (b.indexEquiv (Pi.basisFun ℂ (Fin a)))
  have hc : Set.range c ⊆ Set.range M := by
    intro z hz
    obtain ⟨i,rfl⟩ := hz
    apply Basis.ofSpan_subset hs
    exact ⟨(b.indexEquiv (Pi.basisFun ℂ (Fin a))).symm i, by simp [c, b]⟩
  choose f hf using fun i : Fin a => hc (Set.mem_range_self i)
  have hrows : (M.submatrix f id) = fun i => c i := by
    ext i j
    exact congrFun (hf i) j
  refine ⟨f, ?_⟩
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, Matrix.linearIndependent_rows_iff_isUnit.symm]
  change LinearIndependent ℂ (fun i j => M (f i) j)
  have he : (fun i j => M (f i) j) = c := by
    funext i; exact hf i
  rw [he]
  exact c.linearIndependent

end Matrices

namespace Matrices
open Matrix Submodule

/-- A left inverse gives the spanning condition for the chart selection. -/
theorem span_rows_of_left_inverse {a : ℕ} {r : Type*} [Fintype r] (M : Matrix r (Fin a) ℂ)
    (P : Matrix (Fin a) r ℂ) (h : P * M = 1) :
    ⊤ ≤ span ℂ (Set.range M) := by
  intro v _
  have he : v = (v ᵥ* P) ᵥ* M := by rw [vecMul_vecMul, h, vecMul_one]
  rw [he]
  have hx : (v ᵥ* P) ᵥ* M = ∑ j, ((v ᵥ* P) j) • M j := by
    ext k
    simp [Matrix.vecMul, dotProduct, mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j)))

end Matrices

namespace Matrices
open Matrix

/-- The selected chart exists for every complex frame with a left inverse. -/
theorem bounded_row_chart_of_left_inverse {a : ℕ} {r : Type*} [Fintype r] (M : Matrix r (Fin a) ℂ)
    (P : Matrix (Fin a) r ℂ) (h : P * M = 1) :
    ∃ f : Fin a → r, (M.submatrix f id).det ≠ 0 ∧
      ∀ j i, ‖(M j ᵥ* (M.submatrix f id)⁻¹) i‖ ≤ 1 :=
  exists_maximal_row_chart M (exists_nonsingular_row_minor M (span_rows_of_left_inverse M P h))

end Matrices

namespace Matrices
open Matrix

/-- A nonzero selected minor cannot repeat a row. -/
theorem row_minor_injective {a : ℕ} {r : Type*} (M : Matrix r (Fin a) ℂ)
    {f : Fin a → r} (hf : (M.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro i j he
  by_contra hij
  apply hf
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [Matrix.submatrix_apply, he]

end Matrices
