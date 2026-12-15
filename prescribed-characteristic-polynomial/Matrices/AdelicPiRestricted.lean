module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Order.Filter.Finite

@[expose] public section

namespace Matrices
open Filter
noncomputable section

variable {ι J : Type*} [Finite J] (R : ι → Type*) (A : ∀ i, Set (R i))
    (𝓕 : Filter ι)

def piRestrictedEquiv : (J → RestrictedProduct R A 𝓕) ≃
    RestrictedProduct (fun i => J → R i) (fun i => {x | ∀ j, x j ∈ A i}) 𝓕 where
  toFun x := ⟨fun i j => x j i, Filter.eventually_all.mpr fun j => (x j).property⟩
  invFun x j := ⟨fun i => x i j, x.property.mono fun _ h => h j⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ i, TopologicalSpace (R i)]

 theorem piRestricted_principal_continuous (S : Set ι) :
    Continuous (piRestrictedEquiv (J := J) R A (Filter.principal S)) := by
  apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
  intro i
  apply continuous_pi
  intro j
  exact (RestrictedProduct.continuous_eval i).comp (continuous_apply j)

 theorem piRestricted_principal_symm_continuous (S : Set ι) :
    Continuous (piRestrictedEquiv (J := J) R A (Filter.principal S)).symm := by
  apply continuous_pi
  intro j
  apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
  intro i
  exact (continuous_apply j).comp (RestrictedProduct.continuous_eval i)

 theorem piRestricted_continuous (hA : ∀ i, IsOpen (A i)) :
    Continuous (piRestrictedEquiv (J := J) R A cofinite) := by
  apply (RestrictedProduct.continuous_dom_pi (fun (_ : J) i => hA i)).mpr
  intro S hS
  exact (RestrictedProduct.continuous_inclusion hS).comp
    (piRestricted_principal_continuous R A S)

 theorem piRestricted_symm_continuous :
    Continuous (piRestrictedEquiv (J := J) R A cofinite).symm := by
  apply RestrictedProduct.continuous_dom.mpr
  intro S hS
  exact (continuous_pi fun j => (RestrictedProduct.continuous_inclusion hS).comp
    ((continuous_apply j).comp (piRestricted_principal_symm_continuous R A S)))

end
end Matrices

namespace Matrices
open Filter
noncomputable section

variable {ι J : Type*} [Finite J] (R : ι → Type*) [∀ i, TopologicalSpace (R i)]
    (A : ∀ i, Set (R i))

def piRestrictedHomeomorph (hA : ∀ i, IsOpen (A i)) :
    (J → RestrictedProduct R A cofinite) ≃ₜ
      RestrictedProduct (fun i => J → R i) (fun i => {x | ∀ j, x j ∈ A i}) cofinite where
  toEquiv := piRestrictedEquiv R A cofinite
  continuous_toFun := piRestricted_continuous R A hA
  continuous_invFun := piRestricted_symm_continuous R A

end
end Matrices
