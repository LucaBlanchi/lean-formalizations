module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic

public section

namespace AiMath.QuantumAGZCompat
open scoped BigOperators

 theorem extend_zero_square_sum {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (f : ι↪ι') (v : ι→ℂ) :
    (∑j,‖Function.extend f v 0 j‖^2)=∑i,‖v i‖^2 := by
  classical
  let A : Finset ι':=Finset.univ.image f
  have hz (j : ι') (hj : j∉A) : Function.extend f v 0 j=0 := by
    have hnot : j∉Set.range f := by
      rintro ⟨i,rfl⟩
      exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact Function.extend_apply' (f:=f) v (0:ι'→ℂ) j hnot
  calc
    _ = ∑j∈A,‖Function.extend f v 0 j‖^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ A)
      intro j _ hj
      simp [hz j hj]
    _ = ∑i,‖Function.extend f v 0 (f i)‖^2 := by
      exact Finset.sum_image (fun _ _ _ _ h=>f.injective h)
    _ = _ := Finset.sum_congr rfl fun i _=>by rw [f.injective.extend_apply]

/-- Extension by zero along an embedding of finite bases, as an actual
complex linear isometry on Euclidean spaces. The underlying function is
exactly `Function.extend f ψ.ofLp 0`. -/
@[expose] noncomputable def extendByZero {ι ι' : Type*} [Fintype ι] [Fintype ι'] (f : ι↪ι') :
    EuclideanSpace ℂ ι→ₗᵢ[ℂ] EuclideanSpace ℂ ι' where
  __ :=(Function.ExtendByZero.linearMap ℂ f).withLpMap 2
  norm_map' ψ := by
    have hs : ‖(Function.ExtendByZero.linearMap ℂ f).withLpMap 2 ψ‖^2=‖ψ‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      exact extend_zero_square_sum f ψ.ofLp
    nlinarith [norm_nonneg ((Function.ExtendByZero.linearMap ℂ f).withLpMap 2 ψ),norm_nonneg ψ]

@[simp] theorem extendByZero_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (f : ι↪ι') (ψ : EuclideanSpace ℂ ι) (j : ι') :
    extendByZero f ψ j=Function.extend f ψ.ofLp 0 j := rfl

 theorem extendByZero_apply_eq_zero {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {f : ι↪ι'} {j : ι'} (hj : j∉Set.range f) (ψ : EuclideanSpace ℂ ι) :
    extendByZero f ψ j=0 := by
  exact Function.extend_apply' (f:=f) ψ.ofLp (0:ι'→ℂ) j hj

#print axioms extendByZero
#print axioms extendByZero_apply_eq_zero
end AiMath.QuantumAGZCompat
