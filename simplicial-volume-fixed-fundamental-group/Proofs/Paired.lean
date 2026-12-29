module

public import Proofs.Weight

@[expose] public section

namespace DenseSpectrum

open FreeGroup

variable {X : Type*}

inductive Pairs (R : X → X → Prop) : Letters X → Prop
  | nil : Pairs R []
  | cons {x y u} : R x y → Pairs R u → Pairs R ((x,true) :: (y,false) :: u)

variable {R : X → X → Prop} {u v : Letters X}

theorem Pairs.append (hu : Pairs R u) (hv : Pairs R v) : Pairs R (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => exact .cons h ih

theorem Pairs.neg (hu : Pairs R u) (hs : ∀ {x y}, R x y → R y x) : Pairs R (invRev u) := by
  induction hu with
  | nil => exact .nil
  | cons h _ ih =>
    rw [invRev_cons,invRev_cons,List.append_assoc]
    exact ih.append (.cons (hs h) .nil)

theorem Pairs.cancel (tr : ∀ {x y z}, R x y → R y z → R x z)
    (u : Letters X) (x : X) (b : Bool) (v : Letters X)
    (h : Pairs R (u ++ (x,b) :: (x,!b) :: v)) : Pairs R (u ++ v) := by
  match u with
  | [] => cases h with | cons _ h => exact h
  | [a] =>
    cases h with
    | cons h h' =>
      cases h' with
      | cons h'' h''' => exact .cons (tr h h'') h'''
  | _ :: _ :: u =>
    cases h with
    | cons h h' => exact .cons h (Pairs.cancel tr u x b v h')

theorem Pairs.red (hu : Pairs R u) (tr : ∀ {x y z}, R x y → R y z → R x z)
    (h : Red u v) : Pairs R v := by
  induction h with
  | refl => exact hu
  | tail _ step ih =>
    cases step with
    | not => exact Pairs.cancel (R := R) tr _ _ _ _ ih

variable [DecidableEq X]

def allowed (R : X → X → Prop) (hs : ∀ {x y}, R x y → R y x)
    (ht : ∀ {x y z}, R x y → R y z → R x z) : Subgroup (FreeGroup X) where
  carrier := {g | Pairs R g.toWord}
  one_mem' := by change Pairs R (1 : FreeGroup X).toWord;rw [toWord_one];exact .nil
  inv_mem' := by
    intro g hg
    change Pairs R g⁻¹.toWord
    rw [toWord_inv]
    exact Pairs.neg hg hs
  mul_mem' := by
    intro g h hg hh
    change Pairs R (g*h).toWord
    rw [toWord_mul]
    exact (Pairs.append hg hh).red ht reduce.red

def pair (x y : X) := of x * (of y)⁻¹

omit [DecidableEq X] in
theorem pair_letters (x y : X) : pair x y = FreeGroup.mk [(x,true),(y,false)] := by
  rfl

theorem pair_mem {x y : X} (hs : ∀ {x y}, R x y → R y x)
    (ht : ∀ {x y z}, R x y → R y z → R x z) (h : R x y) :
    pair x y ∈ allowed R hs ht := by
  change Pairs R (pair x y).toWord
  rw [pair_letters,toWord_mk]
  exact (Pairs.cons h Pairs.nil).red ht reduce.red

theorem score_pair {H : X → X → ℝ} (ha : ∀ x y, H y x = -H x y) (x y : X) :
    score H (pair x y) = H x y := by
  by_cases h : x = y
  · subst y
    have hh : H x x = 0 := by linarith [ha x x]
    simp [pair,score,weight,hh]
  · have hh : FreeGroup.IsReduced [(x,true),(y,false)] := by simp [FreeGroup.IsReduced,h]
    rw [pair_letters, score,toWord_mk, hh.reduce_eq]
    simp [weight,contribution]

omit [DecidableEq X] in
def value (b : X → ℝ) (g : FreeGroup X) : ℝ :=
  (FreeGroup.lift (fun x => Multiplicative.ofAdd (b x)) g).toAdd

omit [DecidableEq X] in
theorem value_mul (b : X → ℝ) (g h : FreeGroup X) :
    value b (g*h) = value b g + value b h := by simp [value]

omit [DecidableEq X] in
theorem value_pair (b : X → ℝ) (x y : X) : value b (pair x y) = b x - b y := by
  simp [pair,value,sub_eq_add_neg]

omit [DecidableEq X] in
theorem weight_change (H J : X → X → ℝ) (b : X → ℝ)
    (he : ∀ x y, R x y → J x y - H x y = b x - b y) (hu : Pairs R u) :
    weight J u - weight H u = value b (FreeGroup.mk u) := by
  induction hu with
  | nil => simp [weight,value]
  | @cons x y u h h' ih =>
    have e : FreeGroup.mk ((x,true) :: (y,false) :: u) = pair x y * FreeGroup.mk u := by
      rw [pair_letters,mul_mk];rfl
    rw [e,value_mul,value_pair]
    cases u with
    | nil =>
      simp only [weight,contribution,Bool.not_false,Bool.and_self,ite_true,add_zero] at *
      linarith [he x y h]
    | cons a u =>
      simp [weight,contribution] at *
      linarith [he x y h]

end DenseSpectrum
