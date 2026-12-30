module

public import Proofs.Top.Support

/-! Pushforward, including maps defined continuously only on the support. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

variable {c : Sc X m}

def post (f : C(X,Y)) (x : Sing X m) : Sing Y m := run.symm (f.comp (run x))

def push (f : C(X,Y)) : Sc X m →ₗ[F] Sc Y m := applyCell fun x => cell (post f x)

@[simp] lemma push_cell (f : C(X,Y)) (x : Sing X m) :
    push f (cell x) = cell (post f x) := applyCell_cell _ _

@[simp] lemma run_post (f : C(X,Y)) (x : Sing X m) : run (post f x) = f.comp (run x) :=
  run.apply_symm_apply _

@[simp] lemma run_model (m : ℕ) : run (model m) = ContinuousMap.id _ := run.apply_symm_apply _

@[simp] lemma push_model (x : Sing X m) : push (run x) (cell (model m)) = cell x := by
  rw [push_cell]
  congr 1

lemma post_face (f : C(X,Y)) (x : Sing X (m+1)) (i : ℕ) :
    post f (face i x) = face i (post f x) := by
  apply run.injective
  rw [run_face,run_post,run_post,run_face]
  rfl

lemma bd_push (f : C(X,Y)) (c : Sc X (m+1)) : bd (push f c) = push f (bd c) := by
  have e : (bd (m:=m)).comp (push f) = (push f).comp bd := by
    refine cell_ext fun x => ?_
    simp only [LinearMap.comp_apply,push_cell,bd_cell,map_sum,post_face]
  exact LinearMap.congr_fun e c

lemma aug_push (f : C(X,Y)) (c : Sc X 0) : aug (push f c) = aug c := by
  have e : aug.comp (push f) = aug := by
    refine cell_ext fun x => ?_
    simp
  exact LinearMap.congr_fun e c

lemma push_comp (g : C(Y,Z)) (f : C(X,Y)) (c : Sc X m) :
    push (g.comp f) c = push g (push f c) := by
  have e : push (m:=m) (g.comp f) = (push g).comp (push f) := by
    refine cell_ext fun x => ?_
    rw [LinearMap.comp_apply,push_cell,push_cell,push_cell]
    congr 1
  exact LinearMap.congr_fun e c

lemma push_id (c : Sc X m) : push (ContinuousMap.id X) c = c := by
  have e : push (m:=m) (ContinuousMap.id X) = LinearMap.id := by
    refine cell_ext fun x => ?_
    rw [push_cell,LinearMap.id_apply]
    congr 1
  exact LinearMap.congr_fun e c

lemma inside_push {x : Sing X n} (h : Within U x) (c : Sc (Body n) m) :
    Inside U (push (run x) c) := by
  refine (inside_univ c).map (f:=push (run x)) fun y _ => ?_
  rw [push_cell]
  apply carries_cell
  intro t
  rw [run_post];exact h _

structure Retract (U V : Set X) where
  f : X → X
  cont : ContinuousOn f U
  into : Set.MapsTo f U V
  fix : ∀ x ∈ V, f x = x

namespace Retract
variable (r : Retract U V)

def onCell (x : Sing X m) (h : Within U x) : Sing X m :=
  run.symm ⟨r.f ∘ run x,r.cont.comp_continuous (run x).continuous h⟩

def act : Sc X m →ₗ[F] Sc X m := applyCell fun x =>
  if h : Within U x then cell (r.onCell x h) else 0

lemma run_act (x : Sing X m) (h : Within U x) (t : Body m) :
    run (r.onCell x h) t = r.f (run x t) := by rw [onCell,Equiv.apply_symm_apply];rfl

lemma act_cell (x : Sing X m) (h : Within U x) : r.act (cell x) = cell (r.onCell x h) := by
  rw [act,applyCell_cell,dite_eq_left h]

lemma act_bd {c : Sc X (m+1)} (h : Inside U c) : bd (r.act c) = r.act (bd c) := by
  refine h.ext (f:=bd.comp r.act) (g:=r.act.comp bd) fun x t => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,r.act_cell _ t,bd_cell,bd_cell,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [r.act_cell _ (t.face i)]
  congr 1

include r in
lemma transfer (sub : V ⊆ U) (t : Inside V c) (h : Fills U c) : Fills V c := by
  obtain ⟨a,f,e⟩ := h
  refine ⟨r.act a,?_,?_⟩
  · refine f.map (f:=r.act) fun x hx => ?_
    rw [r.act_cell x hx]
    apply carries_cell
    intro u
    rw [r.run_act]
    exact r.into (hx _)
  rw [r.act_bd f,e]
  refine t.ext (f:=r.act) (g:=LinearMap.id) fun x hx => ?_
  rw [r.act_cell x (fun u => sub (hx u)),LinearMap.id_apply]
  congr 1
  apply run.injective
  ext u
  exact r.fix _ (hx u)

end Retract

end CapVolume.Top
