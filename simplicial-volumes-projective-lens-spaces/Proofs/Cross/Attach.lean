module

public import Proofs.Cross.Natural

/-! Both orders of the cross product yield a natural right inverse to the cap. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

structure Attach {m : ℕ} (z : Sc A X (m+1)) where
  give : {Y : Type} → [TopologicalSpace Y] → ∀ n : ℕ,
    Sc A Y (n+1) →ₗ[A] Sc A (X × Y) (m+n+1)
  unit : ∀ {Y : Type} [TopologicalSpace Y] (x : Sing Y 1), push (footX X Y) (give 0 (cell x)) = z
  comm : ∀ {Y : Type} [TopologicalSpace Y] {n} (x : Sc A Y (n+2)),
    bd (give (n+1) x) = (-1:A)^m • give n (bd x)
  maps : ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {n} (f : C(Y,Z))
    (x : Sc A Y (n+1)), give n (push f x) = push (bothD (ContinuousMap.id X) f) (give n x)

namespace Orientation

variable {z : Sc A X (m+1)} (o : Orientation z)

lemma snip_push (f : C(Y,Z)) (u : Sc A (X × Y) (m+n+1)) :
    o.snip n (push (bothD (ContinuousMap.id X) f) u) = push f (o.snip n u) := by
  induction u using expand_induction with
  | e => simp
  | t _ _ h g => simp [h,g]
  | v _ _ h => simp [h]
  | u x =>
    rw [push_cell,snip_cell,snip_cell,map_smul,push_cell]
    rfl

variable (T : Attach z)

def lifted : Natural A where
  act n := (o.snip n).comp (T.give n)
  start := by
    intro Y _ c
    induction c using expand_induction with
    | e => simp
    | t _ _ h g => simp only [map_add,h,g]
    | v _ _ h => simp only [map_smul,h]
    | u x => rw [LinearMap.comp_apply,snip_start,T.unit,o.unit,one_smul,bd_vertex]
  comm := by
    intro Y _ n c
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    have h := (o.probe Y).bd_cut (T.give (n+1) c)
    rw [T.comm,map_smul,smul_smul,sign_sq,one_smul] at h
    exact h
  push := by
    intro Y Z _ _ n f c
    rw [LinearMap.comp_apply,LinearMap.comp_apply,T.maps,snip_push]

lemma snip_preserves {y : Sc A Y (n+1)} (g : Cycle y) :
    Fills Set.univ (o.snip n (T.give n y) - y) :=
  (o.lifted T).preserves _ g

end Orientation

end CyclicBar.Geo
