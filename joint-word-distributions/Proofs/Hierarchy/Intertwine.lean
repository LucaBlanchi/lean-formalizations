module
public import Proofs.Hierarchy.Orthogonal
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Module
variable {L : Dual F K} {v : K} {T : K ≃ₗ[F] K} {R : K → K}

def transport (a b : K) (T : K ≃ₗ[F] K) (R : K → K) : Box a ≃ Box b :=
  ((boxEquiv a).trans (Equiv.prodShear T.toEquiv fun x =>
    Equiv.prodCongr (T.toEquiv.trans (Equiv.addRight (R x))) (Equiv.refl F))).trans (boxEquiv b).symm

def Tracks (L : Dual F K) (v : K) (T : K ≃ₗ[F] K) (R : K → K) (p : Box a) (q : Box b) :=
  q.x = T p.x ∧ q.s = p.s ∧ L (v*q.z) = L (v*(T p.z + R p.x))

theorem track_lift (h0 : R 0 = 0)
    (hr : ∀ x y, R (x+y) = R x + R y + delta T x y)
    (ha : ∀ x, L (v*T (a*x)) = L (v*(b*T x)))
    (x : Fin s → Box a) (w : FreeGroup (Fin s)) :
    Tracks L v T R (FreeGroup.lift x w)
      (FreeGroup.lift (transport a b T R ∘ x) w) := by
  have sm (i : F) (z : K) : L (v*T (i • (a*z))) = L (v*(i • (b*T z))) := by
    rcases bit i with rfl|rfl <;> simp [ha]
  induction w using FreeGroup.induction_on with
  | one => simp [Tracks,h0]
  | of i =>
    rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
    exact ⟨rfl,rfl,rfl⟩
  | inv_of i ih =>
    rw [map_inv,map_inv]
    obtain ⟨e,f,g⟩ := ih
    refine ⟨e,f,?_⟩
    have iz {c : K} (p : Box c) : (p⁻¹).z = p.z + p.x + p.s • (c*p.x) := rfl
    have ix {c : K} (p : Box c) : (p⁻¹).x = p.x := rfl
    rw [iz,iz,ix,e,f]
    simp only [map_add,mul_add] at g ⊢
    rw [g,sm]
    abel
  | mul i j hi hj =>
    rw [map_mul,map_mul]
    obtain ⟨ei,fi,gi⟩ := hi
    obtain ⟨ej,fj,gj⟩ := hj
    refine ⟨by rw [mx,mx,ei,ej,map_add],by rw [ms,ms,fi,fj],?_⟩
    rw [mz,mz,mx,hr,ei,ej,fi]
    simp only [delta,map_add,mul_add] at gi gj ⊢
    rw [gi,gj,sm]
    generalize L (v * T (pair (FreeGroup.lift x i).x (FreeGroup.lift x j).x)) = k
    have ez := CharTwo.add_self_eq_zero k
    grind

end TwoProfiles
