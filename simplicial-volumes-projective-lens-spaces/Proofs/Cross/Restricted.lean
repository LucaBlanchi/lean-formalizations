module

public import Proofs.Cross.Windows

/-! Homotopies defined on a subset of the target of a singular chain. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {T : Set Y} {cX : Sc A X n}

lemma push_subset {f : C(X,Y)} (g : Set.MapsTo f U T)
    (e : Inside U cX) : Inside T (push f cX) := by
  refine e.map (f:=push f) fun x q => ?_
  rw [push_cell]
  exact carries_cell fun y => g (q y)

lemma Fills.push {f : C(X,Y)} (g : Set.MapsTo f U T)
    (e : Fills U cX) : Fills T (Geo.push f cX) := by
  obtain ⟨z,t,rfl⟩ := e
  exact ⟨_,push_subset g t,bd_push _ _⟩

lemma inside_cylinder (e : Inside U cX) : Inside (Set.univ ×ˢ U) (cylinder cX) := by
  refine e.map (f:=cylinder) fun x q => ?_
  rw [cylinder_cell]
  exact push_subset (f:=along _) (U:=Set.univ) (fun u _ => ⟨trivial,q u.2⟩) (inside_univ _)

structure LocalMap (U : Set X) (T : Set Y) where
  f : X → Y
  cont : ContinuousOn f U
  into : Set.MapsTo f U T

namespace LocalMap

variable (g : LocalMap U T)

def act : Sc A X n →ₗ[A] Sc A Y n :=
  applyCell fun x => if e : Within U x then
    cell ⟨g.f ∘ x,g.cont.comp_continuous x.continuous e⟩ else 0

lemma act_cell (x : Sing X n) (e : Within U x) :
    g.act (A:=A) (cell x) = cell ⟨g.f ∘ x,g.cont.comp_continuous x.continuous e⟩ := by
  rw [act,applyCell_cell,dite_eq_left e]

lemma inside (e : Inside U cX) : Inside T (g.act cX) := by
  refine e.map (f:=g.act) fun x q => ?_
  rw [g.act_cell x q]
  exact carries_cell fun y => g.into (q y)

lemma bd_act {z : Sc A X (n+1)} (e : Inside U z) : bd (g.act z) = g.act (bd z) := by
  refine e.ext (f:=bd.comp g.act) (g:=g.act.comp bd) fun x h => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,g.act_cell _ h,bd_cell,bd_cell,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,g.act_cell _ (h.face i)];rfl

end LocalMap

lemma local_end (g : LocalMap ((Set.univ : Set I) ×ˢ U) U) (t : I) (f : C(X,X))
    (h : ∀ x ∈ U, g.f (t,x) = f x) (e : Inside U cX) :
    g.act (push (wall X t) cX) = push f cX := by
  refine e.ext (f:=g.act.comp (push _)) (g:=push f) fun x q => ?_
  have l : Within (Set.univ ×ˢ U) (post (wall X t) x) := fun y => ⟨trivial,q y⟩
  rw [LinearMap.comp_apply,push_cell,g.act_cell _ l,push_cell]
  exact congrArg cell (ContinuousMap.ext fun y => h _ (q y))

lemma local_deform (g : LocalMap ((Set.univ : Set I) ×ˢ U) U) (f : C(X,X))
    (s : ∀ x ∈ U, g.f (0,x) = x) (t : ∀ x ∈ U, g.f (1,x) = f x)
    (e : Inside U cX) (v : Cycle cX) : Fills U (push f cX - cX) := by
  refine ⟨_,g.inside (inside_cylinder e),?_⟩
  rw [g.bd_act (inside_cylinder e),bd_cylinder _ v,map_sub,local_end g 1 f t e,
    local_end g 0 (ContinuousMap.id X) s e,push_id]

end CyclicBar.Geo
