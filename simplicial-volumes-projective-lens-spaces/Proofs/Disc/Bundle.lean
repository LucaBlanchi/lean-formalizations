module

public import Proofs.Disc.Hopf

/-! The disc bundle as the mapping cylinder of the Hopf projection modulo roots of unity. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

abbrev SourceD (r : ℕ) [NeZero r] := I × Odd r 1 ⊕ Sphere 3

def seams (r : ℕ) [NeZero r] : Setoid (SourceD r) :=
  Relation.EqvGen.setoid fun u v => ∃ x : Sphere 4, ∃ y : Sphere 3,
    y.val = hopfCoord x.val ∧ u = Sum.inl (0,πL (allowed_odd 1 r) x) ∧ v = Sum.inr y

abbrev Disc (r : ℕ) [NeZero r] := Quotient (seams r)

def rim (r : ℕ) [NeZero r] : C(Odd r 1,Disc r) :=
  ⟨fun x => Quotient.mk _ (Sum.inl (1,x)),continuous_quot_mk.comp
    (continuous_inl.comp (continuous_const.prodMk continuous_id))⟩

def heightD (j : Bool) (x : Sphere 3) : ℝ := if j then (x.val 1).re else -(x.val 1).re

def hemi (j : Bool) := {x : Sphere 3 | 0 ≤ heightD j x}

abbrev Fibre := {w : ℂ // ‖w‖ ≤ 1}

def Clutched (r : ℕ) [NeZero r] : Prop :=
  ∃ f : C(Disc r,Sphere 3), ∃ g : Bool → C(Disc r,ℂ),
    (∀ j, ∃ E : {x : Disc r // f x ∈ hemi j} ≃ₜ hemi j × Fibre,
      ∀ x, (E x).1.val = f x.val ∧ (E x).2.val = g j x.val ∧
        (x.val ∈ Set.range (rim r) ↔ ‖g j x.val‖ = 1)) ∧
    ∀ x, ((f x).val 1).re = 0 → g true x = (f x).val 0 ^ r * g false x

def DiscBasis (z : Sc A (Disc r) 5) : Prop :=
  ∃ c : Sc A (Odd r 1) 4, Basis Set.univ c ∧ bd z = push (rim r) c

def RimCycle (z : Sc A (Disc r) 5) : Prop :=
  ∃ c : Sc A (Odd r 1) 4, bd z = push (rim r) c

def RimFills (z : Sc A (Disc r) 5) : Prop :=
  ∃ c : Sc A (Odd r 1) 5, Fills Set.univ (z - push (rim r) c)

def RelativeBasis (z : Sc A (Disc r) 5) : Prop :=
  RimCycle z ∧
  (∀ w : Sc A (Disc r) 5, RimCycle w → ∃ t : A, RimFills (w - t • z)) ∧
  ∀ t : A, RimFills (t • z) → t = 0

def discSupport (A : Type) [CommRing A] (r : ℕ) [NeZero r] :=
  sInf {t : ℕ | ∃ z : Sc A (Disc r) 5, RelativeBasis z ∧ z.support.card = t}

def discMass (D : Type) [NormedCommRing D] (r : ℕ) [NeZero r] :=
  sInf {t : ℝ | ∃ z : Sc D (Disc r) 5, RelativeBasis z ∧ size z = t}

def radial (r : ℕ) [NeZero r] : C(I × Odd r 1,Disc r) :=
  ⟨fun x => Quotient.mk _ (Sum.inl x),continuous_quot_mk.comp continuous_inl⟩

def axis (r : ℕ) [NeZero r] : C(Sphere 3,Disc r) :=
  ⟨fun y => Quotient.mk _ (Sum.inr y),continuous_quot_mk.comp continuous_inr⟩

lemma radial_zero (x : Odd r 1) : radial r (0,x) = axis r (projectBase r x) := by
  obtain ⟨y,rfl⟩ := πL_surj _ x
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨y,hopf y,rfl,rfl,rfl⟩)

lemma rim_inj (r : ℕ) [NeZero r] : Function.Injective (rim r) := by
  let f : SourceD r → Option (Odd r 1) := Sum.elim (fun x => if x.1 = 0 then none
    else some x.2) (fun _ => none)
  have e (x y : SourceD r) (h : seams r x y) : f x = f y := by
    change Relation.EqvGen _ x y at h
    induction h with
    | rel _ _ q =>
      obtain ⟨_,_,_,rfl,rfl⟩ := q
      simp [f]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h g => exact h.trans g
  intro x y g
  have t := e (Sum.inl (1,x)) (Sum.inl (1,y)) (Quotient.exact g)
  simpa [f] using t

def glueD (x : C(I × Odd r 1,Y)) (y : C(Sphere 3,Y))
    (h : ∀ z, x (0,z) = y (projectBase r z)) : C(Disc r,Y) where
  toFun := Quotient.lift (Sum.elim x y) (by
    intro i j g
    change Relation.EqvGen _ i j at g
    induction g with
    | rel _ _ q =>
      obtain ⟨w,z,e,rfl,rfl⟩ := q
      have u : z = hopf w := Subtype.ext e
      rw [u]
      exact h _
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ t u => exact t.trans u)
  continuous_toFun := continuous_quot_lift _ (Continuous.sumElim x.continuous y.continuous)

def foot (r : ℕ) [NeZero r] : C(Disc r,Sphere 3) :=
  glueD ⟨fun x => projectBase r x.2,(projectBase r).continuous.comp continuous_snd⟩
    (ContinuousMap.id _) (fun _ => rfl)

def shrinkD (r : ℕ) [NeZero r] : C(Disc r,C(I,Disc r)) :=
  glueD (ContinuousMap.curry
    ⟨fun x => radial r (x.2*x.1.1,x.1.2),by fun_prop⟩)
    (ContinuousMap.curry ⟨fun x => axis r x.1,by fun_prop⟩)
    (by intro x;ext t;change radial r (t*0,x) = axis r (projectBase r x);rw [mul_zero,radial_zero])

end CyclicBar.Geo
