module

public import Proofs.Geo.Lens

/-! Transfer and periodic exactness on each nonempty simplex orbit. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def chosen (x : Sing (Lens h) n) : Sing (Sphere N) n := (lift_exists x).choose

@[simp] lemma project_chosen (x : Sing (Lens h) n) : post (πL h) (chosen x) = x :=
  (lift_exists x).choose_spec

def tag (h : Order N r) (x : Sing (Sphere N) n) : ZMod r :=
  (lift_unique (project_chosen (post (πL h) x)).symm).choose

lemma tag_eq (h : Order N r) (x : Sing (Sphere N) n) :
    post (deck h (tag h x)) (chosen (post (πL h) x)) = x :=
  (lift_unique (project_chosen (post (πL h) x)).symm).choose_spec

lemma post_add (h : Order N r) (a b : ZMod r) (x : Sing (Sphere N) n) :
    post (deck h (a+b)) x = post (deck h a) (post (deck h b) x) := by
  rw [deck_add];rfl

lemma tag_deck (h : Order N r) (a : ZMod r) (x : Sing (Sphere N) (n+1)) :
    tag h (post (deck h a) x) = a + tag h x := by
  let y := chosen (post (πL h) x)
  let b := tag h (post (deck h a) x)
  have e : post (deck h b) y = post (deck h (a + tag h x)) y := by
    rw [post_add]
    unfold y b
    rw [tag_eq]
    simpa only [post_deck] using tag_eq h (post (deck h a) x)
  apply sub_eq_zero.mp
  apply deck_free h _ (y (StdSimplex.single 0))
  change deck h (b - _) _ = _
  rw [sub_eq_neg_add,deck_add,ContinuousMap.comp_apply]
  have z := DFunLike.congr_fun e (StdSimplex.single 0)
  change deck h b (y (StdSimplex.single 0)) = deck h (a + tag h x) (y (StdSimplex.single 0)) at z
  rw [z,←ContinuousMap.comp_apply,←deck_add,neg_add_cancel,deck_zero]
  rfl

def up : Sc A (Lens h) n →ₗ[A] Sc A (Sphere N) n := applyCell fun x => cell (chosen x)
def transfer : Sc A (Lens h) n →ₗ[A] Sc A (Sphere N) n := (deckSum h).comp up

@[simp] lemma push_up (z : Sc A (Lens h) n) : push (πL h) (up z) = z := by
  have q : (push (A:=A) (m:=n) (πL h)).comp up = LinearMap.id := by
    apply cell_ext
    intro x
    simp [up]
  exact LinearMap.congr_fun q z

lemma push_stepShift (a : ZMod r) (c : Sc A (Sphere N) n) :
    push (πL h) (stepShift h a c) = push (πL h) c := by
  rw [stepShift,←push_comp,show (πL h).comp (deck h a) = πL h from
    ContinuousMap.ext fun _ => πL_deck _ _]

lemma push_stepDiff (c : Sc A (Sphere N) n) : push (πL h) (stepDiff h c) = 0 := by
  rw [stepDiff_eq,map_sub,push_stepShift,sub_self]

lemma push_deckSum (c : Sc A (Sphere N) n) :
    push (πL h) (deckSum h c) = (r : A) • push (πL h) c := by
  rw [deckSum_eq,map_sum]
  simp only [push_stepShift,sum_const,card_univ,ZMod.card,Nat.cast_smul_eq_nsmul]

lemma stepShift_cell (h : Order N r) (a : ZMod r) (x : Sing (Sphere N) n) :
    stepShift (A:=A) h a (cell x) = cell (post (deck h a) x) := push_cell _ _

lemma transfer_push (h : Order N r) (c : Sc A (Sphere N) n) :
    transfer (push (πL h) c) = deckSum h c := by
  have e : transfer.comp (push (A:=A) (m:=n) (πL h)) = deckSum h := by
    apply cell_ext
    intro x
    rw [LinearMap.comp_apply,push_cell,transfer,LinearMap.comp_apply,up,applyCell_cell,
        ←deckSum_stepShift h (tag h x),stepShift_cell,tag_eq]
  exact LinearMap.congr_fun e c

lemma transfer_bd (z : Sc A (Lens h) (n+1)) : transfer (bd z) = bd (transfer z) := by
  conv_lhs => rw [←push_up z]
  rw [bd_push,transfer_push,←bd_deckSum]
  rfl

def select (h : Order N r) : Sc A (Sphere N) n →ₗ[A] Sc A (Sphere N) n :=
  applyCell fun x => if tag h x = 0 then cell x else 0

lemma resolve (h : Order N r) (c : Sc A (Sphere N) (n+1)) :
    ∑ a, stepShift h (-a) (select h (stepShift h a c)) = c := by
  let D := fun a => (stepShift (A:=A) (m:=n+1) h (-a)).comp ((select h).comp (stepShift h a))
  have e : ∑ a, D a = LinearMap.id := by
    apply cell_ext
    intro x
    simp only [LinearMap.sum_apply,D,LinearMap.comp_apply,LinearMap.id_apply,stepShift_cell,select,
      applyCell_cell,tag_deck]
    rw [sum_eq_single (-tag h x)]
    · rw [ite_eq_left (neg_add_cancel _),stepShift_cell,←post_add,neg_add_cancel,deck_zero];rfl
    · intro a _ ha
      rw [ite_eq_right (mt eq_neg_iff_add_eq_zero.mpr ha),map_zero]
    · simp
  simpa only [LinearMap.sum_apply,D,LinearMap.comp_apply,LinearMap.id_apply] using
    LinearMap.congr_fun e c

end CyclicBar.Geo
