module

public import Proofs.Geo.Subdivide

/-! A chain homotopy to barycentric subdivision that preserves supports. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

def prism : (m : ℕ) → Sc A (Body m) (m+1)
  | 0 => 0
  | m+1 => coneCenter (cell (model (m+1)) - sd (cell (model (m+1))) -
      substitute (prism m) (bd (cell (model (m+1)))))

def move : Sc A X m →ₗ[A] Sc A X (m+1) := substitute (prism m)

lemma prism_step (m : ℕ) : prism (A:=A) (m+1) = coneCenter (cell (model (m+1)) -
    sd (cell (model (m+1))) - move (bd (cell (model (m+1))))) := rfl

lemma move_cell (x : Sing X m) : move (A:=A) (cell x) = push (run x) (prism m) :=
  substitute_cell _ _

lemma move_push (f : C(X,Y)) (c : Sc A X m) : move (push f c) = push f (move c) :=
  substitute_push _ _ _

lemma move_zero (c : Sc A X 0) : move c = 0 := by
  have e : move (A:=A) (m:=0) (X:=X) = 0 := by
    refine cell_ext fun x => ?_
    rw [move_cell,prism,map_zero,LinearMap.zero_apply]
  exact LinearMap.congr_fun e c

lemma homotopy (c : Sc A X m) (h : Cycle c) : bd (move c) = c-sd c := by
  induction m generalizing X with
  | zero => rw [move_zero,map_zero,sd_zero,sub_self]
  | succ m ih =>
    have e : bd (prism (A:=A) (m+1)) = cell (model (m+1)) - sd (cell (model (m+1))) -
        move (bd (cell (model (m+1)))) := by
      rw [prism_step]
      apply bd_center
      rw [map_sub,map_sub,bd_sd,ih _ (cycle_bd _),sub_self]
    have q : (bd (A:=A) (m:=m+1)).comp (move (X:=X)) = LinearMap.id - sd - move.comp bd := by
      refine cell_ext fun x => ?_
      rw [LinearMap.comp_apply,move_cell,bd_push,e,map_sub,map_sub,←move_push,←bd_push,
        ←sd_push,push_model,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
        LinearMap.comp_apply]
    have r := LinearMap.congr_fun q c
    change bd c = 0 at h
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply,h,map_zero,sub_zero] at r
    exact r

lemma subdivision_fill {c : Sc A X m} (t : Inside U c) (h : Cycle c) : Fills U (c-sd c) :=
  ⟨_,inside_substitute t (prism m),homotopy _ h⟩

def iterate (k : ℕ) : Sc A X m →ₗ[A] Sc A X m := sd ^ k

@[simp] lemma iterate_zero (c : Sc A X m) : iterate 0 c = c := rfl

lemma iterate_step (k : ℕ) (c : Sc A X m) : iterate (k+1) c = sd (iterate k c) := by
  rw [iterate,pow_succ'];rfl

lemma iterate_push (k : ℕ) (f : C(X,Y)) (c : Sc A X m) :
    iterate k (push f c) = push f (iterate k c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_step,iterate_step,ih,sd_push]

lemma inside_iterate {c : Sc A X m} (t : Inside U c) (k : ℕ) : Inside U (iterate k c) := by
  induction k with
  | zero => exact t
  | succ k ih => rw [iterate_step];exact inside_sd ih

lemma Cycle.iterate {c : Sc A X m} (h : Cycle c) (k : ℕ) : Cycle (Geo.iterate k c) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_step];exact ih.sd

lemma iterate_fill {c : Sc A X m} (t : Inside U c) (h : Cycle c) (k : ℕ) :
    Fills U (c-iterate k c) := by
  induction k with
  | zero =>
    rw [iterate_zero,sub_self]
    exact ⟨0,by simp [Inside,Carries],map_zero _⟩
  | succ k ih =>
    have q := ih.add (subdivision_fill (inside_iterate t k) (h.iterate k))
    rw [sub_add_sub_cancel] at q
    rw [iterate_step];exact q

end CyclicBar.Geo
