module

public import Proofs.Paired

@[expose] public section

namespace DenseSpectrum

open FreeGroup SemidirectProduct

variable {X G : Type*} [Group G] [MulAction G X]

def act (g : G) : FreeGroup X →* FreeGroup X := lift (fun x => of (g • x))

@[simp] theorem act_of (g : G) (x : X) : act g (of x) = of (g • x) := lift_apply_of

theorem act_one (x : FreeGroup X) : act (1:G) x = x := by
  have he : act (1:G) = MonoidHom.id (FreeGroup X) := FreeGroup.ext_hom _ _ (by simp)
  rw [he];rfl

theorem act_mul (g h : G) (x : FreeGroup X) : act (g*h) x = act g (act h x) := by
  have he : act (g*h) = (act g).comp (act h) (M := FreeGroup X) :=
    FreeGroup.ext_hom _ _ (by simp [mul_smul])
  rw [he];rfl

def action (G X : Type*) [Group G] [MulAction G X] : G →* MulAut (FreeGroup X) where
  toFun g := {
    toFun := act g
    invFun := act g⁻¹
    left_inv x := by rw [← act_mul,inv_mul_cancel,act_one]
    right_inv x := by rw [← act_mul,mul_inv_cancel,act_one]
    map_mul' := map_mul _
  }
  map_one' := MulEquiv.ext (fun x => act_one x)
  map_mul' g h := MulEquiv.ext (act_mul g h)

abbrev Shift (G X : Type*) [Group G] [MulAction G X] := FreeGroup X ⋊[action G X] G

theorem mult_left (a b : Shift G X) : (a*b).left = a.left * act a.right b.left := rfl
theorem mult_right (a b : Shift G X) : (a*b).right = a.right * b.right := rfl

theorem act_pair (g : G) (x y : X) : act g (pair x y) = pair (g • x) (g • y) := by
  simp [pair]

def relabel (g : G) (x : X × Bool) : X × Bool := (g • x.1,x.2)

theorem act_list (g : G) (u : Letters X) :
    act g (FreeGroup.mk u) = FreeGroup.mk (u.map (relabel g)) := by
  induction u with
  | nil => exact _root_.map_one _
  | cons a u ih =>
    rw [show FreeGroup.mk (a::u) = FreeGroup.mk [a] * FreeGroup.mk u from rfl,
      _root_.map_mul,ih]
    have e : act g (FreeGroup.mk [a]) = FreeGroup.mk [relabel g a] := by
      obtain ⟨x,b⟩ := a
      cases b
      · change act g (of x)⁻¹ = (of (g • x))⁻¹
        simp
      · exact act_of g x
    rw [e];rfl

variable [DecidableEq X]

theorem act_word (g : G) (u : FreeGroup X) :
    (act g u).toWord = u.toWord.map (relabel g) := by
  have hu : FreeGroup.IsReduced (u.toWord.map (relabel g)) := by
    apply (List.isChain_map _).mpr
    exact List.IsChain.imp (fun _ _ h e => h (MulAction.injective g e)) isReduced_toWord
  conv => lhs;rw [← mk_toWord (x := u),act_list,toWord_mk,hu.reduce_eq]

theorem score_action (g : G) (u : FreeGroup X) (H : X → X → ℝ) :
    score H (act g u) = score (fun x y => H (g • x) (g • y)) u := by
  rw [score,act_word,score]
  generalize u.toWord = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.map_cons]
      rw [List.map_cons] at *
      rw [weight,weight,ih]
      rfl

omit [DecidableEq X] in
theorem value_action (g : G) (u : FreeGroup X) (b : X → ℝ) :
    value b (act g u) = value (fun x => b (g • x)) u := by
  have e : (FreeGroup.lift fun x => Multiplicative.ofAdd (b x)).comp (act g) =
      FreeGroup.lift (fun x => Multiplicative.ofAdd (b (g • x))) :=
    FreeGroup.ext_hom _ _ (by simp)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e u)

end DenseSpectrum
