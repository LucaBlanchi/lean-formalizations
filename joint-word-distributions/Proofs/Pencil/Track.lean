module
public import Proofs.Pencil.Net
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {b c : Net K V W} {s : ℕ}

def reindex (b c : Net K V W) (f : V ≃ V) (L : V →ₗ[K] Dual K W) : Box b ≃ Box c :=
  (coords b).trans ((Equiv.prodShear f fun x => Equiv.addRight (L x)).trans (coords c).symm)

@[simp] theorem reindex_x (f : V ≃ V) (L : V →ₗ[K] Dual K W) (g : Box b) :
    (reindex b c f L g).x = f g.x := rfl
@[simp] theorem reindex_z (f : V ≃ V) (L : V →ₗ[K] Dual K W) (g : Box b) :
    (reindex b c f L g).z = g.z + L g.x := rfl

theorem word_eval (T : V ≃ₗ[K] V) (L : V →ₗ[K] Dual K W) (l : W)
    (ht : iso (b l) (c l) T) (x : Fin s → Box b) (w : FreeGroup (Fin s)) :
    let a := FreeGroup.lift x w
    let d := FreeGroup.lift (reindex b c T.toEquiv L ∘ x) w
    d.x = T a.x ∧ d.z l = a.z l + L a.x l := by
  dsimp only
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp
  | inv_of i ih =>
    rw [map_inv,map_inv]
    simp only [ix,iz,map_neg,LinearMap.neg_apply,ih.1,ih.2]
    exact ⟨trivial,by abel⟩
  | mul u v hu hv =>
    rw [map_mul,map_mul]
    simp only [mx,mz,LinearMap.add_apply,map_add,eval_bracket,hu.1,hu.2,hv.1,hv.2,ht _ _]
    exact ⟨trivial,by abel⟩

end WordTests.Pencil
