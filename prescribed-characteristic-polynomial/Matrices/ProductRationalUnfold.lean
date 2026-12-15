module

public import Matrices.ExactDomainProduct
public import Matrices.RationalRightUnfold

@[expose] public section
namespace Matrices
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] {Γ G : ι → Type*} [∀ i,Group (Γ i)] [∀ i,Group (G i)]
    (j : ∀ i,Γ i →* G i)
def productRationalHom : (∀ i,Γ i) →* (∀ i,G i) where
  toFun x i := j i (x i)
  map_one' := funext fun i => map_one (j i)
  map_mul' x y := funext fun i => map_mul (j i) (x i) (y i)
omit [Fintype ι] in
theorem productRationalHom_injective (hj : ∀ i,Function.Injective (j i)) :
    Function.Injective (productRationalHom j) := by
  intro x y he
  exact funext fun i => hj i (congrFun he i)
omit [Fintype ι] in
theorem productRationalHom_range : (productRationalHom j).range = Subgroup.pi univ (fun i => (j i).range) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact fun i _ => ⟨y i,rfl⟩
  · intro hx
    choose y hy using fun i => hx i (mem_univ _)
    exact ⟨y,funext hy⟩
omit [Fintype ι] in
theorem productRationalDomain_exact (D : ∀ i,Set (G i))
    (hD : ∀ i,∀ x : G i,∃! a : (j i).range,a.val*x ∈ D i) :
    ∀ x : ∀ i,G i,∃! a : (productRationalHom j).range,a.val*x ∈ pi univ D := by
  rw [productRationalHom_range]
  exact productDomain_exact _ _ hD
end
end Matrices
