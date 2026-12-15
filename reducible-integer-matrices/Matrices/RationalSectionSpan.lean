module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section


namespace Matrices
open Submodule Finset

variable {ι : Type*}

def castRatVec (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp [zsmul_eq_mul]

theorem castRatVec_injective : Function.Injective (castRatVec ι) := by
  intro x y he
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun he i)

variable (P : Submodule ℚ (ι → ℚ))

def rationalSection : Submodule ℤ (ι → ℤ) :=
  (P.restrictScalars ℤ).comap (castRatVec ι)

@[simp] theorem mem_rationalSection {z : ι → ℤ} :
    z ∈ rationalSection P ↔ castRatVec ι z ∈ P := Iff.rfl

theorem rationalSection_saturated {z : ι → ℤ} {c : ℤ} (hc : c ≠ 0) :
    c • z ∈ rationalSection P ↔ z ∈ rationalSection P := by
  rw [mem_rationalSection, mem_rationalSection, map_smul, ← Int.cast_smul_eq_zsmul ℚ,
    P.smul_mem_iff (Int.cast_ne_zero.mpr hc)]

variable [Fintype ι]

theorem clear_vector_denominators (x : ι → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ z : ι → ℤ, castRatVec ι z = (d : ℚ) • x := by
  classical
  refine ⟨∏ i, (x i).den, prod_ne_zero_iff.mpr fun i _ => (x i).den_ne_zero,
    fun i => (↑(∏ j ∈ univ.erase i, (x j).den) : ℤ) * (x i).num, ?_⟩
  ext i
  rw [← prod_erase_mul univ (fun j => (x j).den) (mem_univ i)]
  simp [castRatVec, mul_assoc]

theorem rationalSection_span :
    span ℚ (castRatVec ι '' (rationalSection P : Set (ι → ℤ))) = P := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  · intro x hx
    obtain ⟨d, hd, z, he⟩ := clear_vector_denominators x
    apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ) |>.mpr hd)).mp
    apply subset_span
    exact ⟨z, (mem_rationalSection P).mpr (he.symm ▸ P.smul_mem (d : ℚ) hx), he⟩

end Matrices
