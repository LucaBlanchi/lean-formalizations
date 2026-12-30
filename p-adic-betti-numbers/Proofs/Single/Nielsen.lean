module

public import Proofs.Single.Clock

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Label
open Power Grid
variable {X P Q : Type} [Group P] [Group Q]

def β : FreeGroup Bool →* V X := FreeGroup.map Sum.inl

def lift (f : X → FreeGroup Bool) : V X →* V X :=
  FreeGroup.lift (Sum.elim (fun b => of (.inl b)) (fun x => β (f x) * of (.inr x)))

lemma fix (f : X → FreeGroup Bool) : (lift f).comp β = β := by
  ext b : 1; simp [lift,β]

lemma adjust (f : X → FreeGroup Bool) : Function.Injective (lift f) := by
  let g := lift fun x => (f x)⁻¹
  have he : g.comp (lift f) = MonoidHom.id _ := by
    ext a : 1
    rcases a with b|x
    · simp [g,lift]
    have h : g (β (f x)) = (β (f x) : V X) := DFunLike.congr_fun (fix _) (f x)
    rw [MonoidHom.comp_apply,lift,FreeGroup.lift_apply_of,Sum.elim_inr,map_mul,h]
    simp [g,lift]
  exact Function.LeftInverse.injective (show Function.LeftInverse g (lift f) from
    fun a => DFunLike.congr_fun he a)

variable {m : ℕ} [NeZero m]
def slot (j : X ↪ ZMod m) : Bool ⊕ X → ZMod m × Bool :=
  Sum.elim (fun b => (0,b)) (fun x => (j x,true))

def draw (j : X ↪ ZMod m) : V X →* FreeGroup Bool :=
  (encode m).comp (FreeGroup.map (slot j))

lemma draw_inj (j : X ↪ ZMod m) (hj : ∀ x, j x ≠ 0) : Function.Injective (draw j) := by
  apply Grid.injective.comp
  apply FreeGroup.map_injective
  rintro (a|a) (b|b) <;> simp [slot,hj,Ne.symm (hj _)]

lemma draw_bool (j : X ↪ ZMod m) (b : Bool) : draw j (of (.inl b)) = of b ^ m := by
  simp [draw,slot,encode,loopAt,route]

lemma large {m : ℕ} [NeZero m] [Fintype X] (h : Fintype.card X < m) :
    ∃ j : X ↪ ZMod m, ∀ x, j x ≠ 0 := by
  let j := Fintype.equivFin X
  have hj (x) : (j x).val+1 < m := by have := (j x).isLt; omega
  have hv (x) : ((↑((j x).val+1) : ZMod m)).val = (j x).val+1 := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hj x)]
  refine ⟨⟨fun x => ↑((j x).val+1),?_⟩,?_⟩
  · intro x y he
    have hu := congrArg ZMod.val he
    rw [hv,hv] at hu
    exact j.injective (Fin.ext (Nat.succ.inj hu))
  intro x hx
  have hu := congrArg ZMod.val hx
  change ((↑((j x).val+1) : ZMod m)).val = _ at hu
  rw [hv,ZMod.val_zero] at hu
  omega

end Label
end PadicBetti.Single
