module

public import Proofs.Cross.RetractCycles

/-! Integral top cocycles and change of coefficients. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

structure Orientation (z : Sc A X (m+1)) where
  basis : Basis Set.univ z
  eval : Sc A X (m+1) →ₗ[A] A
  zero : ∀ w, eval (bd w) = 0
  unit : eval z = 1

variable {z : Sc A X (m+1)}

lemma Orientation.detect (o : Orientation z) {w : Sc A X (m+1)}
    (e : Cycle w) (t : o.eval w = 0) : Fills Set.univ w := by
  obtain ⟨a,y,h,f⟩ := o.basis.2.2.1 w (inside_univ _) e
  have g : a = 0 := by
    have d := congrArg o.eval f
    simpa [t,o.zero,o.unit] using d
  exact ⟨y,h,by simpa [g] using f⟩

lemma integral_orientation {y : Sc ℤ X (m+1)} (g : Basis Set.univ y) :
    Nonempty (Orientation y) := by
  obtain ⟨R,h,t⟩ := Triangular.split (bd (A:=ℤ) (X:=X) (m:=m))
  choose f j using fun x => g.2.2.1 _ (inside_univ _) (h x)
  have q (x : Sc ℤ X (m+1)) (a : ℤ) (u : Fills Set.univ (R x - a • y)) : f x = a := by
    apply sub_eq_zero.mp
    apply g.2.2.2
    simpa only [sub_smul,sub_sub_sub_cancel_left] using u.sub (j x)
  let L : Sc ℤ X (m+1) →ₗ[ℤ] ℤ := {
    toFun := f
    map_add' := fun x w => q _ _ (by
      rw [map_add,add_smul,add_sub_add_comm];exact (j x).add (j w))
    map_smul' := fun a x => q _ _ (by
      change Fills Set.univ (_ - (a*f x) • y)
      rw [map_smul,←smul_smul,←smul_sub];exact (j x).smul _) }
  refine ⟨g,L,fun w => q _ 0 ?_,q _ 1 ?_⟩
  · rw [t _ (bd_bd _),zero_smul,sub_zero]
    exact ⟨w,inside_univ _,rfl⟩
  rw [t _ g.2.1,one_smul,sub_self]
  exact fills_zero _

variable {B : Type} [CommRing B] (φ : A →+* B)

def extendEval (g : Sc A X m →ₗ[A] A) : Sc B X m →ₗ[B] B :=
  applyCell fun x => φ (g (cell x))

lemma extendEval_coeff (g : Sc A X m →ₗ[A] A) (c : Sc A X m) :
    extendEval φ g (coeff φ c) = φ (g c) := by
  have e : c = ∑ x ∈ c.support, c x • cell x := by simp [cell];exact (Finsupp.sum_single c).symm
  rw [e]
  simp only [map_sum,map_smul,coeff_smul,coeff_cell,smul_eq_mul,map_mul,extendEval,applyCell_cell]

def Orientation.extend (o : Orientation z) (h : Basis Set.univ (coeff φ z)) :
    Orientation (coeff φ z) where
  basis := h
  eval := extendEval φ o.eval
  unit := by rw [extendEval_coeff,o.unit,map_one]
  zero := by
    intro w
    have f : (extendEval φ o.eval).comp bd = 0 := by
      refine cell_ext fun x => ?_
      rw [LinearMap.comp_apply,←coeff_cell φ,←coeff_bd,extendEval_coeff,o.zero,map_zero,
        LinearMap.zero_apply]
    exact LinearMap.congr_fun f w

lemma odd_orientation (A : Type) [CommRing A] (r : ℕ) [NeZero r] (k : ℕ) :
    Nonempty (Orientation (oddClass (A:=A) r k)) := by
  obtain ⟨o⟩ := integral_orientation (odd_basis (A:=ℤ) r k)
  have q := o.extend (Int.castRingHom A) (coeff_basis _ o.basis)
  rw [coeff_oddClass] at q
  exact ⟨q⟩

end CyclicBar.Geo
