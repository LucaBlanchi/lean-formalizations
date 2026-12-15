module

public import Matrices.FlagProducts
public import Matrices.KernelSplit

@[expose] public section


open Polynomial
namespace Matrices

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {r : ℕ} {A : Module.End K V} {f : Fin r → K[X]}

/-- The invariant space at the cut after the first i factors. -/
noncomputable def flagKernel (A : Module.End K V) (f : Fin r → K[X]) (i : ℕ) : Submodule K V :=
  LinearMap.ker (aeval A (prefixProduct f i))

theorem flagKernel_mono (A : Module.End K V) (f : Fin r → K[X]) :
    Monotone (flagKernel A f) := by
  intro i j hij
  obtain ⟨p,hp⟩ := prefixProduct_dvd f hij
  unfold flagKernel
  rw [hp]
  exact le_sup_left.trans sup_ker_aeval_le_ker_aeval_mul

theorem flagKernel_invariant (A : Module.End K V) (f : Fin r → K[X]) (i : ℕ)
    {x : V} (hx : x ∈ flagKernel A f i) : A x ∈ flagKernel A f i := by
  unfold flagKernel at *
  rw [LinearMap.mem_ker] at hx ⊢
  have hc : aeval A (prefixProduct f i) * A = A * aeval A (prefixProduct f i) := by
    simpa only [map_mul, aeval_X] using
      congrArg (aeval A) (mul_comm (prefixProduct f i) X)
  rw [← Module.End.mul_apply, hc, Module.End.mul_apply, hx, map_zero]

@[simp] theorem flagKernel_zero (A : Module.End K V) (f : Fin r → K[X]) :
    flagKernel A f 0 = ⊥ := by
  ext x
  simp [flagKernel, prefixProduct, Module.End.one_apply]

theorem flagKernel_last (h : aeval A (∏ j, f j) = 0) :
    flagKernel A f r = ⊤ := by
  have hp : prefixProduct f r = ∏ j, f j := by
    unfold prefixProduct
    rw [Finset.filter_true_of_mem (fun j _ => j.isLt)]
  rw [flagKernel, hp, h, LinearMap.ker_zero]

theorem flagKernel_split (hf : Pairwise fun j k => IsCoprime (f j) (f k))
    (h : aeval A (∏ j, f j) = 0) (i : ℕ) :
    IsCompl (flagKernel A f i) (LinearMap.ker (aeval A (suffixProduct f i))) ∧
    flagKernel A f i = LinearMap.range (aeval A (suffixProduct f i)) ∧
    LinearMap.ker (aeval A (suffixProduct f i)) = LinearMap.range (aeval A (prefixProduct f i)) :=
  primary_kernel_split (prefix_coprime_suffix hf i) (by rw [prefix_mul_suffix]; exact h)

end Matrices
