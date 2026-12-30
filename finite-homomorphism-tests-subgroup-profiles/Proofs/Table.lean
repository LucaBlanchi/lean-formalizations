module

public import Proofs.Separate

@[expose] public noncomputable section

namespace TwoProfiles.Characters
open Module Classical Representation
open scoped MonoidAlgebra
variable {X Y : Type} [Group X] [Group Y]

structure ClassMap (X Y : Type) [Group X] [Group Y] where
  f : X → Y
  classes : ∀ x y, IsConj (f x) (f y) ↔ IsConj x y
  powers : ∀ x (n : ℕ), IsConj (f (x^n)) ((f x)^n)
  central : ∀ z x, z ∈ Subgroup.center X → f z ∈ Subgroup.center Y →
    IsConj (f (z*x)) (f z*f x)

lemma PowerTables.map [Finite Y] (e : PowerTables X Y) : Nonempty (ClassMap X Y) := by
  let _ := Fintype.ofFinite Y
  obtain ⟨f,hf,_,hp,hr,_⟩ := e
  have one : f 1 = 1 := by simpa using hp 1 0
  refine ⟨f,hf,hp,fun z x hz hz' => separate fun χ hχ => ?_⟩
  apply mul_right_cancel₀ hχ.one
  rw [hχ.multiplication hz']
  have he := (hr χ hχ).multiplication hz x
  simpa only [Function.comp_apply,one] using he

lemma mapped {x y : X} (e : X ≃* Y) (h : IsConj x y) : IsConj (e x) (e y) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨e g,by rw [map_mul,map_mul,map_inv]⟩

lemma mapped_center {x : X} (e : X ≃* Y) (h : x ∈ Subgroup.center X) :
    e x ∈ Subgroup.center Y := by
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨g,rfl⟩ := e.surjective y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp h g]

lemma map_iff (e : X ≃* Y) (x y : X) : IsConj (e x) (e y) ↔ IsConj x y :=
  ⟨fun h => by simpa using mapped e.symm h,mapped e⟩

def ClassMap.pull {A B : Type} [Group A] [Group B] (u : A ≃* X) (v : B ≃* Y)
    (e : ClassMap X Y) : ClassMap A B where
  f x := v.symm (e.f (u x))
  classes x y := by rw [map_iff,e.classes,map_iff]
  powers x n := by rw [map_pow,← map_pow v.symm,map_iff]; exact e.powers _ _
  central z x hz hz' := by
    rw [map_mul,← map_mul v.symm,map_iff]
    exact e.central _ _ (mapped_center u hz) (by simpa using mapped_center v hz')

end TwoProfiles.Characters
