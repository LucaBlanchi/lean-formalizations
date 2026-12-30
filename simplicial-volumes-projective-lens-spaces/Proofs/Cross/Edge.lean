module

public import Proofs.Cross.Attach

/-! Shuffling by a single vertex projects to the original chain. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

open Stair

lemma proj_left (x : Sing X (m+1)) (y : Sing Y 1) :
    push (footX X Y) (joinChains (A:=A) (m+1) (cell x) (cell y)) = cell x := by
  have t : List.ofFn (id : Fin 1 → Fin 1) = [0] := by simp
  rw [join_cell,extCell,t,right_single _ _ _ (by simp),List.map_ofFn,land_fn,push_cell]
  apply congrArg cell
  apply ContinuousMap.ext
  intro u
  change x (StdSimplex.map id u) = x u
  rw [StdSimplex.map_id]

lemma proj_right (x : Sing X (m+1)) (y : Sing Y 1) :
    push (footX X Y) (push (flipD Y X) (joinChains (A:=A) (m+1) (cell y) (cell x))) =
      cell x := by
  have t : List.ofFn (id : Fin 1 → Fin 1) = [0] := by simp
  rw [join_cell,extCell,t,left_single _ _ _ (by simp),List.map_ofFn,land_fn,push_cell,push_cell]
  apply congrArg cell
  apply ContinuousMap.ext
  intro u
  change x (StdSimplex.map id u) = x u
  rw [StdSimplex.map_id]

variable {z : Sc A X (m+1)}

def addFirst (h : Cycle z) : Attach z where
  give n := joinChains (m+n+1) z
  unit := by
    intro Y _ x
    clear h
    induction z using expand_induction with
    | e => simp
    | t _ _ u v => simp [u,v]
    | v _ _ u => simp [u]
    | u y => exact proj_left y x
  comm := by
    intro Y _ n w
    erw [join_bd z w (by omega : m+(n+1) = m+n+1),show bd z = 0 from h]
    simp
  maps := by
    intro Y Z _ _ n f w
    rw [push_join,push_id]

def addLast (h : Cycle z) : Attach z where
  give n := (-1:A)^(m*n) • (push (flipD _ X)).comp ((joinChains (m+n+1)).flip z)
  unit := by
    intro Y _ x
    simp only [mul_zero,pow_zero,one_smul,LinearMap.comp_apply,LinearMap.flip_apply]
    clear h
    induction z using expand_induction with
    | e => simp
    | t _ _ u v => simp [u,v]
    | v _ _ u => simp [u]
    | u y => exact proj_right y x
  comm := by
    intro Y _ n w
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.flip_apply]
    erw [map_smul,bd_push,join_bd w z (by omega : n+1+m = m+n+1),show bd z = 0 from h,
      map_zero,smul_zero,add_zero,smul_smul,Nat.mul_succ,add_comm (m*n),pow_add]
  maps := by
    intro Y Z _ _ n f w
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.flip_apply,map_smul]
    have t : (bothD (ContinuousMap.id X) f).comp (flipD Y X) =
        (flipD Z X).comp (bothD f (ContinuousMap.id X)) := rfl
    rw [←push_comp,t,push_comp,push_join,push_id]

end CyclicBar.Geo
