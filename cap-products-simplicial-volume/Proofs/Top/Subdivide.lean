module

public import Proofs.Top.Center

/-! Barycentric subdivision as a natural chain map on singular chains. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

def substitute (u : Sc (Body m) n) : Sc X m →ₗ[F] Sc X n :=
  applyCell fun x => push (run x) u

@[simp] lemma substitute_cell (u : Sc (Body m) n) (x : Sing X m) :
    substitute u (cell x) = push (run x) u := applyCell_cell _ _

lemma inside_substitute {c : Sc X m} (t : Inside U c) (u : Sc (Body m) n) :
    Inside U (substitute u c) := by
  refine t.map (f:=substitute u) fun x h => ?_
  rw [substitute_cell]
  exact inside_push h _

lemma substitute_push (u : Sc (Body m) n) (f : C(X,Y)) (c : Sc X m) :
    substitute u (push f c) = push f (substitute u c) := by
  have e : (substitute u).comp (push f) = (push f).comp (substitute u) := by
    refine cell_ext fun x => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_cell,substitute_cell,substitute_cell,
      run_post,push_comp]
  exact LinearMap.congr_fun e c

def subModel : (m : ℕ) → Sc (Body m) m
  | 0 => cell (model 0)
  | m+1 => coneCenter (substitute (subModel m) (bd (cell (model (m+1)))))

def sd : Sc X m →ₗ[F] Sc X m := substitute (subModel m)

lemma sd_cell (x : Sing X m) : sd (cell x) = push (run x) (subModel m) :=
  substitute_cell _ _

lemma sd_push (f : C(X,Y)) (c : Sc X m) : sd (push f c) = push f (sd c) :=
  substitute_push _ _ _

lemma sd_zero (c : Sc X 0) : sd c = c := by
  have e : sd (m:=0) (X:=X) = LinearMap.id := by
    refine cell_ext fun x => ?_
    rw [sd_cell,subModel,push_model,LinearMap.id_apply]
  exact LinearMap.congr_fun e c

lemma subModel_step (m : ℕ) :
    subModel (m+1) = coneCenter (sd (bd (cell (model (m+1))))) := rfl

lemma bd_sd (c : Sc X (m+1)) : bd (sd c) = sd (bd c) := by
  suffices q : bd (subModel (m+1)) = sd (bd (cell (model (m+1)))) by
    have e : (bd (m:=m)).comp (sd (X:=X)) = sd.comp bd := by
      refine cell_ext fun x => ?_
      rw [LinearMap.comp_apply,LinearMap.comp_apply,sd_cell,bd_push,q,←sd_push,←bd_push,push_model]
    exact LinearMap.congr_fun e c
  clear c
  induction m with
  | zero => rw [subModel_step,bd_center_zero _ (by rw [sd_zero,aug_bd])]
  | succ m ih =>
    have e : (bd (m:=m)).comp (sd (X:=Body (m+2))) = sd.comp bd := by
      refine cell_ext fun x => ?_
      rw [LinearMap.comp_apply,LinearMap.comp_apply,sd_cell,bd_push,ih,←sd_push,←bd_push,push_model]
    have h := LinearMap.congr_fun e (bd (cell (model (m+2))))
    rw [LinearMap.comp_apply,LinearMap.comp_apply,bd_bd,map_zero] at h
    rw [subModel_step,bd_center _ h]

lemma inside_sd {c : Sc X m} (t : Inside U c) : Inside U (sd c) := inside_substitute t _

lemma Cycle.sd {c : Sc X m} (e : Cycle c) : Cycle (Top.sd c) := by
  cases m with
  | zero => trivial
  | succ m =>
    change bd c = 0 at e
    change bd (Top.sd c) = 0
    rw [bd_sd,e,map_zero]

end CapVolume.Top
