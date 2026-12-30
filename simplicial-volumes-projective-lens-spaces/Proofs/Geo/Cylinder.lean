module

public import Proofs.Geo.Heavy

/-! An acyclic-model construction of the singular prism for a homotopy. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def wall (X : Type) [TopologicalSpace X] (t : I) : C(X,I × X) :=
  ⟨fun x => (t,x),by fun_prop⟩

def along (f : C(X,Y)) : C(I × X,I × Y) :=
  ⟨fun x => (x.1,f x.2),by fun_prop⟩

def walls (z : Sc A (I × Body m) n) : Sc A X m →ₗ[A] Sc A (I × X) n :=
  applyCell fun x => push (along (run x)) z

lemma wall_push (f : C(X,Y)) (t : I) (c : Sc A X n) :
    push (along f) (push (wall X t) c) = push (wall Y t) (push f c) := by
  rw [←push_comp,←push_comp]
  rfl

lemma walls_push (f : C(X,Y)) (z : Sc A (I × Body m) n) (c : Sc A X m) :
    push (along f) (walls z c) = walls z (push f c) := by
  have e : (push (along f)).comp (walls z) = (walls z).comp (push f) := by
    refine cell_ext fun x => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,walls,applyCell_cell,push_cell,walls,applyCell_cell,
      ←push_comp]
    rfl
  exact LinearMap.congr_fun e c

def tube (m : ℕ) : Contraction (Set.univ : Set (I × Body (m+1))) where
  center := (0,center m)
  mem := trivial
  f z := (σ z.1 * z.2.1,segmentToCenter z.1 z.2.2)
  cont := by
    apply Continuous.continuousOn
    apply Continuous.prodMk
    · fun_prop
    have e : Continuous (Function.uncurry (segmentToCenter (m:=m))) := by
      apply make_cont
      intro i
      simp only [Function.uncurry,segmentToCenter,make_val]
      fun_prop
    exact e.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  into := by intros;trivial
  start x _ := Prod.ext (by simp) ((shrink m).start _ trivial)
  stop x _ := Prod.ext (by simp) ((shrink m).stop _ trivial)

def block : (m : ℕ) → Sc A (I × Body m) (m+1)
  | 0 => 0
  | m+1 => (tube m).cone (push (wall _ 1) (cell (model (m+1))) -
      push (wall _ 0) (cell (model (m+1))) -
      walls (block m) (bd (cell (model (m+1)))))

def cylinder : Sc A X m →ₗ[A] Sc A (I × X) (m+1) := walls (block m)

lemma cylinder_cell (x : Sing X m) : cylinder (A:=A) (cell x) = push (along (run x)) (block m) :=
  applyCell_cell _ _

lemma bd_cylinder (c : Sc A X m) (h : Cycle c) :
    bd (cylinder c) = push (wall X 1) c - push (wall X 0) c := by
  induction m generalizing X with
  | zero =>
    have e : (bd (A:=A) (m:=0)).comp (cylinder (X:=X)) = push (wall X 1) - push (wall X 0) := by
      refine cell_ext fun x => ?_
      simp only [LinearMap.comp_apply,cylinder_cell,block,map_zero,LinearMap.sub_apply,push_cell,
        eq_empty,sub_self]
    exact LinearMap.congr_fun e c
  | succ m ih =>
    have e : bd (block (A:=A) (m+1)) = push (wall _ 1) (cell (model (m+1))) -
        push (wall _ 0) (cell (model (m+1))) - cylinder (bd (cell (model (m+1)))) := by
      rw [block,(tube m).bd_cone (inside_univ _)]
      unfold cylinder at *
      simp only [map_sub,bd_push,bd_push,ih _ (cycle_bd _),sub_self,map_zero,sub_zero]
    have q : (bd (A:=A) (m:=m+1)).comp (cylinder (X:=X)) =
        push (wall X 1) - push (wall X 0) - cylinder.comp bd := by
      refine cell_ext fun x => ?_
      rw [LinearMap.comp_apply,cylinder_cell,bd_push,e,map_sub,map_sub,wall_push,wall_push,
        cylinder,walls_push,←bd_push,push_model,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.comp_apply]
      rfl
    have t := LinearMap.congr_fun q c
    change bd c = 0 at h
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
      LinearMap.comp_apply,h,map_zero,sub_zero] at t
    exact t

lemma deform (H : C(I × X,X)) (p : ∀ x, H (0,x) = x)
    {c : Sc A X m} (t : Cycle c) : Fills Set.univ (push (H.comp (wall X 1)) c - c) := by
  refine ⟨push H (cylinder c),inside_univ _,?_⟩
  have e : H.comp (wall X 0) = ContinuousMap.id X := ContinuousMap.ext p
  rw [bd_push,bd_cylinder _ t,map_sub,←push_comp,←push_comp,e,push_id]

end CyclicBar.Geo
