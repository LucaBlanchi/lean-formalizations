module

public import Proofs.Deck
public import Proofs.Transport

/-! A window of a cellular cochain complex, specified by two matrices
over the integral group ring. A row is a finite list of signed incidences.
We push the incidences to the target group, so the dense source does not
enter the definitions. -/
@[expose] public noncomputable section

namespace NonNormalTower.Cells

open Classical Module

variable {E X Y I J K : Type} [Group E] (R : Type) [CommRing R]

abbrev Rows (E I J : Type) := J → List (I × E × ℤ)

def sumRow (α : Motion E X) (D : List (I × E × ℤ)) (x : X) (v : X → I → R) :=
  (D.map fun (i,g,z) => z • v (α g x) i).sum

def cob (α : Motion E X) (D : Rows E I J) : (X → I → R) →ₗ[R] (X → J → R) where
  toFun v x j := sumRow R α (D j) x v
  map_add' v w := by
    funext x j
    simp only [Pi.add_apply]
    unfold sumRow
    induction D j with
    | nil => simp
    | cons a t ih => rcases a with ⟨i,g,z⟩; simp [add_add_add_comm]
  map_smul' k v := by
    funext x j
    simp only [Pi.smul_apply,RingHom.id_apply]
    unfold sumRow
    induction D j with
    | nil => simp
    | cons a t ih =>
      rcases a with ⟨i,g,z⟩
      simp only [List.map_cons,List.sum_cons,Pi.smul_apply,smul_add,smul_comm z k] at ih ⊢
      rw [ih]

def regular (E : Type) [Group E] : Motion E E := MulAction.toPermHom E E

def shift (E I : Type) [Group E] : E →* Module.End R (E → I → R) where
  toFun g :=
    { toFun := fun v x => v (x*g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext v x i; change v (x*1) i = v x i; rw [mul_one]
  map_mul' := by
    intro g h
    ext v x i
    change v (x*(g*h)) i = v (x*g*h) i
    rw [mul_assoc]

lemma shift_cob (D : Rows E I J) (g : E) (x : E → I → R) :
    cob R (regular E) D (shift R E I g x) = shift R E J g (cob R (regular E) D x) := by
  funext y j
  change sumRow R (regular E) _ y _ = sumRow R (regular E) _ (y*g) x
  unfold sumRow
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,h,z⟩ _
  change z • x (h*y*g) i = z • x (h*(y*g)) i
  rw [mul_assoc]

def restrictRows (H : Subgroup E) (I : Type) : ((E ⧸ H) → I → R) →ₗ[R] (E → I → R) where
  toFun x g := x ↑g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_inj (H : Subgroup E) (I : Type) : Function.Injective (restrictRows R H I) := by
  intro v w e
  funext y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  exact congrFun e g

lemma restrict_cob (H : Subgroup E) (D : Rows E I J) (x : (E ⧸ H) → I → R) :
    restrictRows R H J (cob R (cosets H) D x) = cob R (regular E) D (restrictRows R H I x) := rfl

def invariantEquiv (H : Subgroup E) (I : Type) :
    ((E ⧸ H) → I → R) ≃ₗ[R] linFixed (shift R E I) H := by
  let f := (restrictRows R H I).codRestrict (linFixed (shift R E I) H) fun x g hg => by
    funext y
    change x ↑(y*g) = x ↑y
    rw [show (↑(y*g) : E ⧸ H) = ↑y by rw [eq_comm,QuotientGroup.eq,inv_mul_cancel_left];exact hg]
  apply LinearEquiv.ofBijective f
  refine ⟨fun _ _ h => restrict_inj R H I (congrArg Subtype.val h),?_⟩
  rintro ⟨x,hx⟩
  let y : E ⧸ H → I → R := Quotient.lift x (by
    intro g h he
    have hg := (QuotientGroup.eq (s:=H)).mp (Quotient.sound he)
    have eq := congrFun (hx _ hg) g
    change x (g*(g⁻¹*h)) = x g at eq
    simpa using eq.symm)
  exact ⟨y,rfl⟩

end NonNormalTower.Cells
