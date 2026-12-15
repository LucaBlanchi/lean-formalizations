module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Rat

@[expose] public section


namespace Matrices

open Module Submodule

variable {n : ℕ} {ι : Type*} [Fintype ι]

noncomputable def rationalToReal (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp [Rat.smul_def]

/-- Cast a rational left inverse of the column matrix. -/
theorem rationalToReal_linearIndependent {v : ι → Fin n → ℚ} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i => rationalToReal n (v i)) := by
  classical
  let A : Matrix (Fin n) ι ℚ := Matrix.of fun i j => v j i
  have hi : Function.Injective A.toLin' := (Matrix.mulVec_injective_iff (M := A)).mpr hv
  obtain ⟨g, hg⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' g
  have h : B * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show B.toLin' = g from Matrix.toLin'_toMatrix' g, hg]
  let φ := Rat.castHom ℝ
  have h' : B.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero φ) (map_one φ)]
  apply (Matrix.mulVec_injective_iff (M := A.map φ)).mp
  have hl : Function.LeftInverse (B.map φ).mulVec (A.map φ).mulVec := by
    intro x
    rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  exact hl.injective

variable (P : Submodule ℚ (Fin n → ℚ))

def realSpan : Submodule ℝ (Fin n → ℝ) :=
  span ℝ (Set.range (fun x : P => rationalToReal n x.val))

theorem realSpan_basis_span (b : Basis ι ℚ P) :
    span ℝ (Set.range (fun i => rationalToReal n (b i).val)) = realSpan P := by
  apply le_antisymm
  · exact span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨b i,rfl⟩)
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  let f := (rationalToReal n).comp P.subtype
  change f x ∈ _
  rw [← b.sum_repr x, map_sum]
  apply sum_mem
  intro i _
  rw [map_smul]
  exact (span ℝ (Set.range (fun i => rationalToReal n (b i).val))).smul_of_tower_mem _
    (subset_span (Set.mem_range_self i))

noncomputable def realSpanBasis (b : Basis ι ℚ P) : Basis ι ℝ (realSpan P) :=
  (Basis.span (rationalToReal_linearIndependent (b.linearIndependent.map' P.subtype
    P.ker_subtype))).map (LinearEquiv.ofEq _ _ (realSpan_basis_span P b))

@[simp] theorem realSpanBasis_apply (b : Basis ι ℚ P) (i : ι) :
    (realSpanBasis P b i).val = rationalToReal n (b i).val := by
  rw [realSpanBasis, Basis.map_apply, Basis.span_apply]; rfl

theorem realSpan_finrank : finrank ℝ (realSpan P) = finrank ℚ P := by
  rw [finrank_eq_card_basis (realSpanBasis P (Module.finBasis ℚ P)), Fintype.card_fin]

end Matrices
