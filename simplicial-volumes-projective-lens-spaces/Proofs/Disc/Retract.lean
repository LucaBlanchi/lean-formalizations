module

public import Proofs.Disc.Bundle

/-! Relative top homology via the boundary isomorphism. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma sphere2_high (A : Type) [CommRing A] (e : n ≠ 3) :
    High A (Set.univ : Set (Sphere 3)) n := by
  let h := antipodal 3
  have t := (globe_stage (A:=A) h (by omega : 2*1 ≤ 3)).half
    (by omega : 2*1 < 3) (globe_first _ _) (globe_inv h _)
  rw [half_all (show 3 = 2*1+1 from rfl)] at t
  exact t.acyclic n e

def contractD (r : ℕ) [NeZero r] : C(I × Disc r,Disc r) :=
  ⟨fun x => shrinkD r x.2 x.1,
    (ContinuousMap.continuous_uncurry_of_continuous (shrinkD r)).comp continuous_swap⟩

lemma contractD_start : (contractD r).comp (wall _ 0) = (axis r).comp (foot r) := by
  ext x
  induction x using Quotient.inductionOn with
  | _ x =>
    rcases x with ⟨t,z⟩|y
    · change radial r (0*t,z) = axis r (projectBase r z)
      rw [zero_mul,radial_zero]
    rfl

lemma contractD_stop : (contractD r).comp (wall _ 1) = ContinuousMap.id _ := by
  ext x
  induction x using Quotient.inductionOn with
  | _ x =>
    rcases x with ⟨t,z⟩|y
    · change radial r (1*t,z) = radial r (t,z)
      rw [one_mul]
    rfl

lemma Cycle.push {c : Sc A X (n+1)} (e : Cycle c) (f : C(X,Y)) : Cycle (Geo.push f c) := by
  change bd c = 0 at e
  change bd _ = 0
  rw [bd_push,e,map_zero]

lemma disc_high (A : Type) [CommRing A] (r : ℕ) [NeZero r] (e : n+1 ≠ 3) :
    High A (Set.univ : Set (Disc r)) (n+1) := by
  intro z _ h
  have v := push_fills (axis r) (sphere2_high A e _ (inside_univ _) (h.push (foot r)))
  have q : Fills Set.univ (z - push (axis r) (push (foot r) z)) := by
    refine ⟨push (contractD r) (cylinder z),inside_univ _,?_⟩
    rw [bd_push,bd_cylinder z h,map_sub,←push_comp,←push_comp,contractD_start,
      contractD_stop,push_id,push_comp]
  simpa using q.add v

lemma DiscBasis.exists (A : Type) [CommRing A] (r : ℕ) [NeZero r] :
    ∃ z : Sc A (Disc r) 5, DiscBasis z := by
  have t := odd_basis (A:=A) r 1
  obtain ⟨z,_,e⟩ := disc_high A r (by decide : 3+1 ≠ 3) _
    (inside_univ _) (Cycle.push t.2.1 (rim r))
  exact ⟨z,_,t,e⟩

lemma DiscBasis.change {B : Type} [CommRing B] (φ : A →+* B)
    {z : Sc A (Disc r) 5} (h : DiscBasis z) : DiscBasis (coeff φ z) := by
  obtain ⟨u,t,e⟩ := h
  refine ⟨_,coeff_basis φ t,?_⟩
  rw [←coeff_bd,e,coeff_push]

end CyclicBar.Geo
