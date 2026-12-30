module

public import Proofs.Cross.ShuffleBound

/-! Natural chain endomorphisms fixing augmentation preserve every singular class. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

structure Natural (A : Type) [CommRing A] where
  act : {X : Type} → [TopologicalSpace X] → ∀ n : ℕ, Sc A X (n+1) →ₗ[A] Sc A X (n+1)
  start : ∀ {X : Type} [TopologicalSpace X] (z : Sc A X 1), bd (act 0 z) = bd z
  comm : ∀ {X : Type} [TopologicalSpace X] {n} (z : Sc A X (n+2)),
    bd (act (n+1) z) = act n (bd z)
  push : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n} (f : C(X,Y))
    (z : Sc A X (n+1)), act n (Geo.push f z) = Geo.push f (act n z)

namespace Natural

variable (F : Natural A)

def full : ∀ n : ℕ, Sc A X n →ₗ[A] Sc A X n
  | 0 => LinearMap.id
  | n+1 => F.act n

lemma full_bd (c : Sc A X (m+1)) : bd (F.full _ c) = F.full _ (bd c) := by
  cases m with
  | zero => exact F.start _
  | succ _ => exact F.comm _

def modelMove : (m : ℕ) → Sc A (Body m) (m+1)
  | 0 => 0
  | m+1 => coneCenter (F.full _ (cell (model (m+1))) - cell (model (m+1)) -
      substitute (modelMove m) (bd (cell (model (m+1)))))

def moveN : Sc A X m →ₗ[A] Sc A X (m+1) := substitute (F.modelMove m)

lemma moveN_cell (x : Sing X m) : F.moveN (cell x) = Geo.push (run x) (F.modelMove m) :=
  substitute_cell _ _

lemma moveN_push (f : C(X,Y)) (c : Sc A X m) :
    F.moveN (Geo.push f c) = Geo.push f (F.moveN c) := substitute_push _ _ _

lemma natural_homotopy (c : Sc A X m) (h : Cycle c) : bd (F.moveN c) = F.full _ c-c := by
  induction m generalizing X with
  | zero =>
    have e : F.moveN (m:=0) (X:=X) = 0 := by
      refine cell_ext fun x => ?_
      rw [F.moveN_cell,modelMove,map_zero,LinearMap.zero_apply]
    rw [e,LinearMap.zero_apply,map_zero,full,LinearMap.id_apply,sub_self]
  | succ m ih =>
    have e : bd (F.modelMove (m+1)) = F.full _ (cell (model (m+1))) - cell (model (m+1)) -
        F.moveN (bd (cell (model (m+1)))) := by
      rw [modelMove]
      apply bd_center
      unfold moveN at ih
      rw [map_sub,map_sub,F.full_bd,ih _ (cycle_bd _),sub_self]
    have q : (bd (A:=A) (m:=m+1)).comp (F.moveN (X:=X)) =
        F.full _ - LinearMap.id - F.moveN.comp bd := by
      refine cell_ext fun x => ?_
      rw [LinearMap.comp_apply,F.moveN_cell,bd_push,e,map_sub,map_sub,←F.moveN_push,←bd_push,
        full,←F.push,push_model,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
        LinearMap.comp_apply]
      rfl
    have r := LinearMap.congr_fun q c
    change bd c = 0 at h
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply,h,map_zero,sub_zero] at r
    exact r

lemma preserves (c : Sc A X (n+1)) (h : Cycle c) : Fills Set.univ (F.act n c-c) :=
  ⟨_,inside_univ _,F.natural_homotopy c h⟩

end Natural

end CyclicBar.Geo
