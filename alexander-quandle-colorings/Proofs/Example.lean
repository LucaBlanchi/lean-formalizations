module
public import Proofs.Main
public import Mathlib.Data.Matrix.Reflection
@[expose] public section
noncomputable section
namespace Alexander
open Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

def X₃ : Matrix (Fin 3) (Fin 3) ℤ := !![2,1,0;0,2,3;0,0,2]

def diff (r : A →+ A) (x : A) := r x - 2 • x

def upper (r : A →+ A) (x : A × A) :=
  diff r (diff r x.1) = 3 • x.2 ∧ diff r x.2 = 0

def lower (r : A →+ A) (x : A × A) :=
  diff r (diff r x.1) = 0 ∧ diff r x.2 = 3 • x.1

theorem xu (r : A →+ A) (x : Fin 3 → A) :
    (∀ i, r (x i) = dot (X₃ i) x) ↔ x 1 = diff r (x 0) ∧ upper r (x 0,x 2) := by
  simp [Fin.forall_fin_succ,dot,X₃,Fin.sum_univ_succ,upper,diff]
  constructor <;> rintro ⟨a,b,c⟩ <;> simp only [two_nsmul,three_nsmul] at * <;> grind

theorem xl (r : A →+ A) (x : Fin 3 → A) :
    (∀ i, r (x i) = dot (X₃.transpose i) x) ↔ x 0 = diff r (x 1) ∧ lower r (x 1,x 2) := by
  simp [Fin.forall_fin_succ,dot,X₃,Fin.sum_univ_succ,lower,diff]
  constructor <;> rintro ⟨a,b,c⟩ <;> simp only [two_nsmul,three_nsmul] at * <;> grind

theorem countU (r : A →+ A) : test r X₃ = Nat.card {x // upper r x} := by
  unfold test
  simp only [xu]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨(x.val 0,x.val 2),x.property.2⟩
    invFun := fun x => ⟨![x.val.1,diff r x.val.1,x.val.2],rfl,x.property⟩
    left_inv := fun x => Subtype.ext (funext fun i => by
      fin_cases i
      · rfl
      · exact x.property.1.symm
      · rfl)
    right_inv := fun _ => rfl }

theorem countL (r : A →+ A) : test r X₃.transpose = Nat.card {x // lower r x} := by
  unfold test
  simp only [xl]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨(x.val 1,x.val 2),x.property.2⟩
    invFun := fun x => ⟨![diff r x.val.1,x.val.1,x.val.2],rfl,x.property⟩
    left_inv := fun x => Subtype.ext (funext fun i => by
      fin_cases i
      · exact x.property.1.symm
      · rfl
      · rfl)
    right_inv := fun _ => rfl }
end Alexander
