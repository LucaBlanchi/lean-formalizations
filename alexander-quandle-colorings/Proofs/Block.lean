module
public import Proofs.Pair
@[expose] public section
noncomputable section
namespace Alexander
open Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

open Matrix
variable [DecidableEq I]

def special (X : Matrix I I ℤ) := fromBlocks 0 X (X.transpose - 1) 0

omit [Fintype I] in
theorem special_skew (X : Matrix I I ℤ) :
    special X - (special X).transpose = fromBlocks 0 1 (-1) 0 := by
  ext i j; cases i <;> cases j <;> simp [special, one_apply]; grind

theorem special_det (X : Matrix I I ℤ) :
    (special X - (special X).transpose).det = 1 := by
  rw [special_skew]
  let L : Matrix (I ⊕ I) (I ⊕ I) ℤ := fromBlocks 1 0 (-1) 1
  let U : Matrix (I ⊕ I) (I ⊕ I) ℤ := fromBlocks 1 1 0 1
  have e : (fromBlocks 0 1 (-1) 0 : Matrix (I ⊕ I) (I ⊕ I) ℤ) = L * U * L := by
    simp [L,U,fromBlocks_multiply]
  rw [e, det_mul, det_mul]
  simp [L,U]

def mirror (r : A →+ A) := AddMonoidHom.id A - r

theorem special_eq (r : A →+ A) (X : Matrix I I ℤ) (x : I ⊕ I → A) :
    mat r (special X) x = 0 ↔
      (∀ i, r (x (.inr i)) = dot (X i) (x ∘ Sum.inr)) ∧
      (∀ i, mirror r (x (.inl i)) = dot (X.transpose i) (x ∘ Sum.inl)) := by
  change (fun i => dot (special X i) x - r (dot ((special X - (special X).transpose) i) x)) = 0 ↔ _
  rw [special_skew, funext_iff, Sum.forall]
  simp [special, dot, Fintype.sum_sum_type, Matrix.one_apply, sub_smul, sum_sub_distrib,
    mirror, ite_smul]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> intro i <;> specialize h i <;> specialize k i <;> grind

theorem special_count (r : A →+ A) (X : Matrix I I ℤ) :
    colors r (special X) = Nat.card A * (test r X * test (mirror r) X.transpose) := by
  unfold colors test
  apply congrArg (Nat.card A * ·)
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun x => (⟨x.val ∘ Sum.inr, ((special_eq _ _ _).mp x.property).1⟩,
      ⟨x.val ∘ Sum.inl, ((special_eq _ _ _).mp x.property).2⟩)
    invFun := fun x => ⟨Sum.elim x.2.val x.1.val, (special_eq _ _ _).mpr ⟨x.1.property,x.2.property⟩⟩
    left_inv := fun x => Subtype.ext (funext fun i => by cases i <;> rfl)
    right_inv := fun x => rfl }

variable [Fintype A]
omit [DecidableEq I] in
theorem dual_count (r : A →+ A) (X : Matrix I I ℤ) :
    test (mirror r) X.transpose = test (dual r) X := by
  let f : (I → A) → I → A := fun x i => dot (X.transpose i) x - mirror r (x i)
  let g : (I → AddChar A ℂ) → I → AddChar A ℂ := fun y j => dot (X j) y - dual r (y j)
  have e := kernelTranspose f g (by
    intro x y
    simp only [f,g,dot, evalSum, AddChar.map_sub_eq_div, AddChar.sub_apply',
      AddChar.sum_apply, AddChar.zsmul_apply, AddChar.map_zsmul_eq_zpow, prod_div_distrib]
    rw [prod_comm]
    rfl)
  simpa only [test, funext_iff, Pi.zero_apply, f, g, sub_eq_zero, eq_comm (a := dot _ _)] using e
end Alexander
