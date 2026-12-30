module

public import Proofs.Cross.Grid

/-! The shuffle on singular simplices and its boundary. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Stair
variable {α β D E : Type} [AddCommGroup D] [AddCommGroup E]


lemma reindex_stairs {γ δ : Type} (f : List (γ × δ) → D) (u : α → γ) (v : β → δ)
    (xs : List α) (ys : List β) :
    stairs f (xs.map u) (ys.map v) =
      stairs (fun w => f (w.map (Prod.map u v))) xs ys := by
  induction xs generalizing f ys with
  | nil => simp
  | cons x xs l =>
    induction ys generalizing f with
    | nil => simp
    | cons y ys r =>
      by_cases q : xs ≠ [] ∨ ys ≠ []
      · have t : xs.map u ≠ [] ∨ ys.map v ≠ [] := by simpa using q
        rw [List.map_cons,List.map_cons,step _ _ _ _ _ t,step _ _ _ _ _ q,List.length_map]
        rw [←List.map_cons,←List.map_cons,l,r]
        rfl
      push Not at q
      simp [q]

def extCell (d : ℕ) (x : Sing X m) (y : Sing Y n) : Sc A (X × Y) d :=
  stairs (land d x y) (List.ofFn id) (List.ofFn id)

lemma extCell_l (x : Sing X m) (y : Sing Y n) (u : Fin j → Fin m) :
    stairs (land (A:=A) i x y) (List.ofFn u) (List.ofFn id) =
      extCell i (x.comp (reindex u)) y := by
  have t := reindex_stairs (land (A:=A) i x y) u id (List.ofFn id) (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_id,land_l] at t
  exact t

lemma extCell_r (x : Sing X m) (y : Sing Y n) (u : Fin j → Fin n) :
    stairs (land (A:=A) i x y) (List.ofFn id) (List.ofFn u) =
      extCell i x (y.comp (reindex u)) := by
  have t := reindex_stairs (land (A:=A) i x y) id u (List.ofFn id) (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_id,land_r] at t
  exact t

lemma ext_bd (x : Sing X (m+1)) (y : Sing Y (n+1)) (e : m+n = i+1) :
    bd (extCell (A:=A) (i+2) x y) =
      ∑ a : Fin (m+1), (-1:A)^a.val • extCell (i+1) (face a x) y +
      (-1:A)^m • ∑ b : Fin (n+1), (-1:A)^b.val • extCell (i+1) x (face b y) := by
  let f := land (A:=A) (i+1) x y
  let a := List.ofFn (id : Fin (m+1) → Fin (m+1))
  let b := List.ofFn (id : Fin (n+1) → Fin (n+1))
  change bd.toAddMonoidHom (stairs (land (i+2) x y) a b) = _
  rw [stairs_map]
  refine Eq.trans (stairs_eq _ _ _ (alt f) fun w t => bd_land _ _ _ (by
    simp [a,b] at t;omega)) ?_
  rw [stairs_alt f a b (by simp [a,b];omega)]
  unfold a b f
  rw [alt_fn,alt_fn]
  simp only [List.length_ofFn,Nat.add_sub_cancel,Function.id_comp,extCell_l,extCell_r,face,
    twist_smul (A:=A)]

end Stair

end CyclicBar.Geo
