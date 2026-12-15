module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Data.Rat.Cast.CharZero

@[expose] public section


namespace Matrices

variable {K E L : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [AddCommGroup L] (f : L →ₗ[ℤ] E) (P : Submodule K E)

/-- The lattice vectors whose images lie in a fixed subspace. -/
def latticeSection : Submodule ℤ L := (P.restrictScalars ℤ).comap f

omit [CharZero K] in
@[simp] theorem mem_latticeSection {x : L} : x ∈ latticeSection f P ↔ f x ∈ P := Iff.rfl

theorem latticeSection_primitive {z : ℤ} (hz : z ≠ 0) {x : L} :
    z • x ∈ latticeSection f P ↔ x ∈ latticeSection f P := by
  rw [mem_latticeSection, mem_latticeSection, map_smul, ← Int.cast_smul_eq_zsmul K]
  exact P.smul_mem_iff (Int.cast_ne_zero.mpr hz)

theorem latticeSection_quotient_torsionFree :
    Module.IsTorsionFree ℤ (L ⧸ latticeSection f P) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro z y hy
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  obtain ⟨x, rfl⟩ := (latticeSection f P).mkQ_surjective y
  rw [← map_smul] at hy
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy ⊢
  exact (latticeSection_primitive f P hz).mp hy

variable [Module.Finite ℤ L]

theorem latticeSection_quotient_free :
    Module.Free ℤ (L ⧸ latticeSection f P) := by
  have := latticeSection_quotient_torsionFree f P
  exact Module.free_of_finite_type_torsion_free'

theorem latticeSection_split :
    ∃ s : (L ⧸ latticeSection f P) →ₗ[ℤ] L, (latticeSection f P).mkQ.comp s = LinearMap.id := by
  have := latticeSection_quotient_free f P
  exact (latticeSection f P).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (latticeSection f P).mkQ_surjective)

/-- Coordinate inclusion of the standard integral lattice. -/
def rationalLatticeInclusion (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp [zsmul_eq_mul]

theorem rationalSection_quotient_free {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) :
    Module.Free ℤ ((Fin n → ℤ) ⧸ latticeSection (rationalLatticeInclusion n) W) :=
  latticeSection_quotient_free _ _

end Matrices
