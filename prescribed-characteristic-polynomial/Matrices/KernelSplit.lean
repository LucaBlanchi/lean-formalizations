module

public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section


/-! Primary decomposition for each cut in the invariant flag of §3. -/
namespace Matrices

open Polynomial

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f g : K[X]}

theorem primary_kernels_isCompl (hc : IsCoprime f g) (h : aeval A (f * g) = 0) :
    IsCompl (LinearMap.ker (aeval A f)) (LinearMap.ker (aeval A g)) := by
  refine ⟨disjoint_ker_aeval_of_isCoprime A hc, ?_⟩
  rw [codisjoint_iff, sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hc, h, LinearMap.ker_zero]

theorem primary_kernel_eq_range (hc : IsCoprime f g) (h : aeval A (f * g) = 0) :
    LinearMap.ker (aeval A f) = LinearMap.range (aeval A g) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨aeval A v x, ?_⟩
    rw [mul_comm v g] at huv
    have H := congrArg (fun p : K[X] => aeval A p x) huv
    simpa only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      hx, map_zero, zero_add, Module.End.one_apply] using H
  · rintro ⟨y, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul, h]
    rfl

theorem primary_kernel_split (hc : IsCoprime f g) (h : aeval A (f * g) = 0) :
    IsCompl (LinearMap.ker (aeval A f)) (LinearMap.ker (aeval A g)) ∧
    LinearMap.ker (aeval A f) = LinearMap.range (aeval A g) ∧
    LinearMap.ker (aeval A g) = LinearMap.range (aeval A f) :=
  ⟨primary_kernels_isCompl hc h, primary_kernel_eq_range hc h,
    primary_kernel_eq_range hc.symm (by rw [mul_comm]; exact h)⟩

end Matrices
