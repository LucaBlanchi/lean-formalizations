module
public import Proofs.Wilson.Plane

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] {a b : Net F V W} {s r : ℕ}

def carry (a b : Net F V W) (P : V ≃ₗ[F] V) : Box a ≃ Box b where
  toFun g := ⟨P g.x,g.z⟩
  invFun g := ⟨P.symm g.x,g.z⟩
  left_inv _ := Box.ext (P.symm_apply_apply _) rfl
  right_inv _ := Box.ext (P.apply_symm_apply _) rfl

variable {P : V ≃ₗ[F] V} {f : Dual F V}

theorem follows (h : ∀ x y, f x = 0 → f y = 0 → bracket b (P x) (P y) = bracket a x y)
    (x : Fin s → Box a) (hx : ∀ i, f (x i).x = 0) (w : FreeGroup (Fin s)) :
    f (FreeGroup.lift x w).x = 0 ∧
      FreeGroup.lift (carry a b P ∘ x) w = carry a b P (FreeGroup.lift x w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    rw [map_one,map_one]
    exact ⟨map_zero _,Box.ext (map_zero P).symm rfl⟩
  | of i => simp [hx]
  | inv_of i ih =>
    rw [map_inv,map_inv,ih.2]
    exact ⟨by simp [hx],Box.ext (map_neg P _).symm rfl⟩
  | mul u v hu hv =>
    rw [map_mul,map_mul,hu.2,hv.2]
    refine ⟨by simp [hu.1,hv.1],Box.ext (map_add P _ _).symm ?_⟩
    exact congrArg ((FreeGroup.lift x u).z + (FreeGroup.lift x v).z + ·) (h _ _ hu.1 hv.1)

theorem solves (h : ∀ x y, f x = 0 → f y = 0 → bracket b (P x) (P y) = bracket a x y)
    (x : Fin s → Box a) (hx : ∀ i, f (x i).x = 0) (w : Words s r) :
    δ (lift r (FreeGroup.lift (carry a b P ∘ x)) w) = δ (lift r (FreeGroup.lift x) w) := by
  have e : lift r (FreeGroup.lift (carry a b P ∘ x)) w = 1 ↔ lift r (FreeGroup.lift x) w = 1 := by
    rw [funext_iff,funext_iff (f := lift r (FreeGroup.lift x) w)]
    apply forall_congr'
    intro i
    change FreeGroup.lift (carry a b P ∘ x) (w i) = 1 ↔ FreeGroup.lift x (w i) = 1
    rw [(follows h x hx (w i)).2,← (carry a b P).injective.eq_iff (a := FreeGroup.lift x (w i))]
    rw [show carry a b P 1 = 1 from Box.ext (map_zero P) rfl]
  unfold δ
  split <;> split <;> aesop

end WordTests.Wilson
