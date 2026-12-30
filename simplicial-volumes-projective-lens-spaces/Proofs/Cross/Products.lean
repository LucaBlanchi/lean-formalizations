module

public import Proofs.Cross.Cross

/-! Naturality and extension of scalars for the shuffle product. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def bothD {T : Type} [TopologicalSpace T] (f : C(X,Y)) (g : C(Z,T)) : C(X × Z,Y × T) :=
  ⟨Prod.map f g,f.continuous.prodMap g.continuous⟩

def flipD (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y,Y × X) :=
  ⟨Prod.swap,continuous_swap⟩

open Stair

lemma push_join {T : Type} [TopologicalSpace T] (f : C(X,Y)) (g : C(Z,T))
    (x : Sc A X m) (y : Sc A Z n) :
    push (bothD f g) (joinChains i x y) = joinChains i (push f x) (push g y) := by
  induction x using expand_induction with
  | e => simp
  | t _ _ u v => simp [u,v]
  | v _ _ u => simp [u]
  | u a =>
    induction y using expand_induction with
    | e => simp
    | t _ _ u v => simp [u,v]
    | v _ _ u => simp [u]
    | u b =>
      rw [push_cell,push_cell,join_cell,join_cell,extCell,extCell]
      rw [←LinearMap.toAddMonoidHom_coe,stairs_map]
      apply stairs_eq
      intro w _
      simp only [LinearMap.toAddMonoidHom_coe,land]
      split
      · rw [push_cell];rfl
      rw [map_zero]

lemma coeff_join {B : Type} [CommRing B] (φ : A →+* B) (x : Sc A X m) (y : Sc A Y n) :
    coeff φ (joinChains i x y) = joinChains i (coeff φ x) (coeff φ y) := by
  induction x using expand_induction with
  | e => simp
  | t _ _ u v => simp [u,v]
  | v _ _ u => simp [coeff_smul,u]
  | u a =>
    induction y using expand_induction with
    | e => simp
    | t _ _ u v => simp [u,v]
    | v _ _ u => simp [coeff_smul,u]
    | u b =>
      rw [coeff_cell,coeff_cell,join_cell,join_cell,extCell,extCell,stairs_map]
      apply stairs_eq
      intro w _
      simp only [land]
      split
      · rw [coeff_cell]
      rw [map_zero]

lemma rep_join {c x : Sc A X (m+1)} {z y : Sc A Y (n+1)} (e : m+n = i+1)
    (t : Cycle c) (h : Rep c x) (g : Rep z y) :
    Rep (joinChains (i+2) c z) (joinChains (i+2) x y) := by
  refine ⟨join_cycle _ _ e h.1 g.1,?_⟩
  have v := (join_left_fill _ _ e h.2 g.1).add (join_right_fill _ _ e t g.2)
  simpa only [map_sub,LinearMap.sub_apply,sub_add_sub_cancel] using v

end CyclicBar.Geo
