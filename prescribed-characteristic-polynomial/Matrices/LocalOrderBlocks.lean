module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The proportion of additive automorphisms is supermultiplicative under products.
Two elementary shears give the lower bound without a classification of endomorphism rings. -/
namespace Matrices.LocalOrder
noncomputable section

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem finite_hom (M N : Type) [AddCommGroup M] [AddCommGroup N] [Finite M] [Finite N] :
    Finite (M →+ N) := Finite.of_injective (fun f : M →+ N => (f : M → N)) DFunLike.coe_injective

private def shear (b : N →+ M) : M × N ≃+ M × N where
  toFun p := (p.1 + b p.2,p.2)
  invFun p := (p.1 - b p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' x y := by simp [add_add_add_comm]

private def blockAut (x : (M ≃+ M) × (N ≃+ N) × (N →+ M) × (M →+ N)) :
    M × N ≃+ M × N :=
  (shear x.2.2.1).trans ((x.1.prodCongr x.2.1).trans
    ((AddEquiv.prodComm).trans ((shear x.2.2.2).trans (AddEquiv.prodComm))))

private theorem blockAut_apply (a : M ≃+ M) (d : N ≃+ N) (b : N →+ M) (c : M →+ N)
    (x : M) (y : N) :
    blockAut (a,d,b,c) (x,y) = (a (x+b y),d y + c (a (x+b y))) := rfl

private theorem blockAut_injective : Function.Injective (blockAut (M := M) (N := N)) := by
  rintro ⟨a,d,b,c⟩ ⟨a',d',b',c'⟩ he
  have hh (x : M) (y : N) := DFunLike.congr_fun he (x,y)
  simp only [blockAut_apply,Prod.mk.injEq] at hh
  have ha : a = a' := by ext x; simpa using (hh x 0).1
  subst a'
  have hb : b = b' := by ext y; simpa using a.injective (hh 0 y).1
  subst b'
  have hc : c = c' := by
    ext z
    obtain ⟨x,rfl⟩ := a.surjective z
    simpa using (hh x 0).2
  subst c'
  have hd : d = d' := by ext y; exact add_right_cancel (hh 0 y).2
  subst d'
  rfl

private def blocks (f : M × N →+ M × N) :
    (M →+ M) × (N →+ N) × (N →+ M) × (M →+ N) :=
  (((AddMonoidHom.fst _ _).comp f).comp (AddMonoidHom.inl _ _),
   ((AddMonoidHom.snd _ _).comp f).comp (AddMonoidHom.inr _ _),
   ((AddMonoidHom.fst _ _).comp f).comp (AddMonoidHom.inr _ _),
   ((AddMonoidHom.snd _ _).comp f).comp (AddMonoidHom.inl _ _))

private theorem blocks_injective : Function.Injective (blocks (M := M) (N := N)) := by
  intro f g h
  simp only [blocks,Prod.mk.injEq] at h
  apply DFunLike.ext
  rintro ⟨x,y⟩
  have hx : f (x,0) = g (x,0) :=
    Prod.ext (DFunLike.congr_fun h.1 x) (DFunLike.congr_fun h.2.2.2 x)
  have hy : f (0,y) = g (0,y) :=
    Prod.ext (DFunLike.congr_fun h.2.2.1 y) (DFunLike.congr_fun h.2.1 y)
  rw [show (x,y) = (x,0) + (0,y) by simp,map_add,map_add,hx,hy]

def AutBound (M : Type) [AddCommGroup M] (c : ℕ) : Prop :=
  Nat.card (M →+ M) ≤ c * Nat.card (M ≃+ M)

theorem AutBound.prod [Finite M] [Finite N] {c d : ℕ} (hm : AutBound M c)
    (hn : AutBound N d) : AutBound (M × N) (c*d) := by
  let := finite_hom M M
  let := finite_hom M N
  let := finite_hom N M
  let := finite_hom N N
  have h := Nat.card_le_card_of_injective _ (blocks_injective (M := M) (N := N))
  have g := Nat.card_le_card_of_injective _ (blockAut_injective (M := M) (N := N))
  simp only [Nat.card_prod] at h g
  unfold AutBound at *
  refine h.trans (le_trans (Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hn)) ?_)
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ g)
  ring

end
end Matrices.LocalOrder
