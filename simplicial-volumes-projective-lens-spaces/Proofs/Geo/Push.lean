module

public import Proofs.Geo.Support

/-! Pushforward, including maps defined continuously only on the support. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {c : Sc A X m}

def post (f : C(X,Y)) (x : Sing X m) : Sing Y m := run.symm (f.comp (run x))

def push (f : C(X,Y)) : Sc A X m →ₗ[A] Sc A Y m := applyCell fun x => cell (post f x)

@[simp] lemma push_cell (f : C(X,Y)) (x : Sing X m) :
    push (A:=A) f (cell x) = cell (post f x) := applyCell_cell _ _

@[simp] lemma run_post (f : C(X,Y)) (x : Sing X m) : run (post f x) = f.comp (run x) :=
  run.apply_symm_apply _

@[simp] lemma run_model (m : ℕ) : run (model m) = ContinuousMap.id _ := run.apply_symm_apply _

@[simp] lemma push_model (x : Sing X m) : push (A:=A) (run x) (cell (model m)) = cell x := by
  rw [push_cell]
  congr 1

lemma post_face (f : C(X,Y)) (x : Sing X (m+1)) (i : Fin (m+1)) :
    post f (face i x) = face i (post f x) := by
  apply run.injective
  rw [run_face,run_post,run_post,run_face]
  rfl

lemma bd_push (f : C(X,Y)) (c : Sc A X (m+1)) : bd (push f c) = push f (bd c) := by
  have e : (bd (A:=A) (m:=m)).comp (push f) = (push f).comp bd := by
    refine cell_ext fun x => ?_
    simp only [LinearMap.comp_apply,push_cell,bd_cell,map_sum,map_smul,post_face]
  exact LinearMap.congr_fun e c

lemma push_comp (g : C(Y,Z)) (f : C(X,Y)) (c : Sc A X m) :
    push (g.comp f) c = push g (push f c) := by
  have e : push (A:=A) (m:=m) (g.comp f) = (push g).comp (push f) := by
    refine cell_ext fun x => ?_
    rw [LinearMap.comp_apply,push_cell,push_cell,push_cell]
    congr 1
  exact LinearMap.congr_fun e c

lemma push_id (c : Sc A X m) : push (ContinuousMap.id X) c = c := by
  have e : push (A:=A) (m:=m) (ContinuousMap.id X) = LinearMap.id := by
    refine cell_ext fun x => ?_
    rw [push_cell,LinearMap.id_apply]
    congr 1
  exact LinearMap.congr_fun e c

lemma inside_push {x : Sing X n} (h : Within U x) (c : Sc A (Body n) m) :
    Inside U (push (run x) c) := by
  refine (inside_univ c).map (f:=push (run x)) fun y _ => ?_
  rw [push_cell]
  apply carries_cell
  intro t
  rw [run_post];exact h _

end CyclicBar.Geo
