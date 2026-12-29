module
public import Proofs.Binary
public import Mathlib.GroupTheory.FreeGroup.Basic
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra

variable {I G H : Type} [Group G] [Group H]

def Same (x : I → G) (y : I → H) := ∀ w : FreeGroup I,
    FreeGroup.lift x w = 1 ↔ FreeGroup.lift y w = 1

theorem same_of_local (x : I → G) (y : I → H) (e : G ≃ H)
    (h : ∀ i g, e (g*x i) = e g*y i) : Same x y := by
  have k (w : FreeGroup I) (g : G) : e (g * FreeGroup.lift x w) = e g * FreeGroup.lift y w := by
    induction w using FreeGroup.induction_on generalizing g with
    | one => simp
    | of i => simpa using h i g
    | inv_of i ih =>
      apply mul_right_cancel (b := y i)
      simp [← h]
    | mul u v a b => rw [map_mul (FreeGroup.lift x),map_mul (FreeGroup.lift y),← mul_assoc,b,a,mul_assoc]
  intro w
  have z := k w 1
  rw [one_mul] at z
  rw [← e.injective.eq_iff,z]
  simp

variable {a b : K}

def liftChart (a b u v : K) (S : K ≃ₗ[F] K) (R : K → K) : Box a ≃ Box b :=
  ((chart a u).symm.trans (Equiv.prodShear S.toEquiv fun d =>
    Equiv.prodCongr (S.toEquiv.trans (Equiv.addRight (R d))) (Equiv.refl F))).trans (chart b v)

@[simp] theorem liftCoord (a b u v : K) (S : K ≃ₗ[F] K) (R : K → K) (d z : K) (s : F) :
    liftChart a b u v S R (coord a u d z s) = coord b v (S d) (S z + R d) s := by
  change liftChart a b u v S R (chart a u (d,z,s)) = _
  unfold liftChart
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem local_mul (a b u v : K) (S : K ≃ₗ[F] K) (R : K → K)
    (hr : ∀ x y, R (x+y) = R x + R y + delta S x y)
    (hv : S ((1+a)*u) = (1+b)*v)
    (d z : K) (t : F) (hd : S (a*d) = b*S d) (g : Box a) :
    liftChart a b u v S R (g * coord a u d z t) =
    liftChart a b u v S R g * coord b v (S d) (S z + R d) t := by
  obtain ⟨⟨x,y,s⟩,rfl⟩ := (chart a u).surjective g
  change liftChart a b u v S R (coord a u x y s * _) =
    liftChart a b u v S R (coord a u x y s) * _
  rw [coord_mul,liftCoord,liftCoord,coord_mul,map_add,hr]
  simp only [map_add,map_smul,hv,hd,delta]
  congr 1
  grind

theorem same_zero (a b : K) (x z : I → K) :
    Same (fun i => coord a 0 (x i) (z i) 0) (fun i => coord b 0 (x i) (z i) 0) := by
  let f (k : K) (i : I) := coord k 0 (x i) (z i) 0
  have h (w : FreeGroup I) : ∃ d r : K, ∀ k : K, FreeGroup.lift (f k) w = coord k 0 d r 0 := by
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0,0,fun k => by rw [map_one]; simp [coord]; rfl⟩
    | of i => exact ⟨x i,z i,by simp [f]⟩
    | inv_of i ih =>
      obtain ⟨d,r,e⟩ := ih
      refine ⟨d,r+d,fun k => ?_⟩
      rw [map_inv,e]
      apply inv_eq_of_mul_eq_one_right
      rw [coord_mul]
      simp [coord,CharTwo.add_self_eq_zero,← add_assoc]
      rfl
    | mul _ _ p q =>
      obtain ⟨d,r,e⟩ := p
      obtain ⟨l,m,t⟩ := q
      exact ⟨d+l,r+m+pair d l,fun k => by rw [map_mul,e,t,coord_mul]; simp⟩
  intro w
  obtain ⟨d,r,e⟩ := h w
  change FreeGroup.lift (f a) w = 1 ↔ FreeGroup.lift (f b) w = 1
  rw [e,e]
  simp [Box.ext_iff,coord]
end TwoProfiles
