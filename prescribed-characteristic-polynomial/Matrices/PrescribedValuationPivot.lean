module

public import Matrices.PrescribedPivot
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

namespace Matrices.Prescribed
open Matrix Submodule Module
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
private theorem vexists_nonsingular_row_minor {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Type*} [Fintype r] (M : Matrix r (ι) K)
    (hs : ⊤ ≤ span K (Set.range M)) :
    ∃ f : ι → r, (M.submatrix f id).det ≠ 0 := by
  classical
  let b := Basis.ofSpan hs
  let c := b.reindex (b.indexEquiv (Pi.basisFun K (ι)))
  have hc : Set.range c ⊆ Set.range M := by
    intro z hz
    obtain ⟨i,rfl⟩ := hz
    apply Basis.ofSpan_subset hs
    exact ⟨(b.indexEquiv (Pi.basisFun K (ι))).symm i, by simp [c, b]⟩
  choose f hf using fun i : ι => hc (Set.mem_range_self i)
  have hrows : (M.submatrix f id) = fun i => c i := by
    ext i j
    exact congrFun (hf i) j
  refine ⟨f, ?_⟩
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, Matrix.linearIndependent_rows_iff_isUnit.symm]
  change LinearIndependent K (fun i j => M (f i) j)
  have he : (fun i j => M (f i) j) = c := by
    funext i; exact hf i
  rw [he]
  exact c.linearIndependent


private theorem vspan_rows_of_left_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Type*} [Fintype r] (M : Matrix r (ι) K)
    (P : Matrix (ι) r K) (h : P * M = 1) :
    ⊤ ≤ span K (Set.range M) := by
  intro v _
  have he : v = (v ᵥ* P) ᵥ* M := by rw [vecMul_vecMul, h, vecMul_one]
  rw [he]
  have hx : (v ᵥ* P) ᵥ* M = ∑ j, ((v ᵥ* P) j) • M j := by
    ext k
    simp [Matrix.vecMul, dotProduct, mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j)))



variable {a n : ℕ}

theorem valuation_minor (v : Valuation K Γ) (X : Matrix (Fin a) (Fin n) K)
    (Y : Matrix (Fin n) (Fin a) K) (h : X * Y = 1) :
    ∃ M : Matrix (Fin a) (Fin n) K, ∃ N : Matrix (Fin n) (Fin a) K,
      (∀ i j,v (M i j) ≤ 1) ∧ (∀ i j,v (N i j) ≤ 1) ∧ X * N * M = X := by
  classical
  have ht : Yᵀ * Xᵀ = 1 := by rw [← transpose_mul,h,transpose_one]
  obtain ⟨f₀,hf₀⟩ := vexists_nonsingular_row_minor Xᵀ (vspan_rows_of_left_inverse Xᵀ Yᵀ ht)
  rw [← transpose_submatrix,det_transpose] at hf₀
  obtain ⟨f,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun f : Fin a → Fin n => v (X.submatrix id f).det) ⟨f₀, Finset.mem_univ _⟩
  let H := X.submatrix id f
  have hv : 0 < v H.det := lt_of_lt_of_le (pos_of_ne_zero ((map_ne_zero v).mpr hf₀))
    (hm f₀ (Finset.mem_univ _))
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr fun h => by rw [h,map_zero] at hv;exact lt_irrefl _ hv
  let N := (1 : Matrix (Fin n) (Fin n) K).submatrix id f
  have hs : X*N = H := by
    ext i j
    simp [mul_apply,N,H,one_apply]
  refine ⟨H⁻¹ * X,N,?_,?_,?_⟩
  · intro i j
    have he := congrFun (H.det_smul_inv_mulVec_eq_cramer (fun t => X t j) hu) i
    rw [cramer_apply,Pi.smul_apply,smul_eq_mul] at he
    have hd : H.updateCol i (fun t => X t j) = X.submatrix id (Function.update f i j) := by
      ext k l
      by_cases hl : l=i
      · subst l; simp
      simp [H,hl]
    rw [hd] at he
    have hb := hm (Function.update f i j) (Finset.mem_univ _)
    rw [← he,map_mul] at hb
    apply (mul_le_mul_iff_right₀ hv).mp
    rw [mul_one]
    exact hb
  · intro i j
    simp [N,one_apply];split <;> simp
  rw [hs,← Matrix.mul_assoc,Matrix.mul_nonsing_inv H hu,Matrix.one_mul]

end Matrices.Prescribed
