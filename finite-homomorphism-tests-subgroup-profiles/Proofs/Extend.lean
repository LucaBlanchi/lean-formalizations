module
public import Proofs.Match
public import Mathlib.Algebra.Module.ZMod
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {K : Type} [Field K] [Fintype K]
section
variable {F : Type} [Field F] [Algebra F K]

variable {J : Type} [Fintype J]

theorem extend {V : Type} [AddCommGroup V] [Module F V] (f g : V →ₗ[F] K)
    (h : LinearMap.ker f = LinearMap.ker g) :
    ∃ S : K ≃ₗ[F] K, ∀ x, S (f x) = g x := by
  let t := f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans g.quotKerEquivRange)
  obtain ⟨S,hs⟩ := Submodule.exists_linearEquiv_restrict_eq t
  refine ⟨S,fun x => ?_⟩
  have e := hs (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa [t,LinearMap.quotKerEquivRange_apply_mk] using e.symm

theorem match_vectors [Fintype F] (a b : K)
    (ha : Fintype.card J < (minpoly F a).natDegree)
    (hb : Fintype.card J < (minpoly F b).natDegree) :
    ∃ e : (J → K) ≃ (J → K), ∀ x, ∃ S : K ≃ₗ[F] K, ∀ i,
      S (x i) = e x i ∧ S (a * x i) = b * e x i := by
  obtain ⟨e,he⟩ := iso_match a b ha hb
  refine ⟨e,fun x => ?_⟩
  obtain ⟨S,hs⟩ := extend _ _ (he x)
  refine ⟨S,fun i => ⟨?_,?_⟩⟩
  · simpa [sys,Pi.single_apply,ite_mul] using hs (0,Pi.single i 1)
  simpa [sys,Pi.single_apply,ite_mul] using hs (Pi.single i 1,0)

end
variable [CharP K 2]
attribute [local instance] ZMod.algebra

def pair (x y : K) := (frobeniusEquiv K 2).symm (x*y)

@[simp] theorem pair_self (x : K) : pair x x = x := by
  apply (frobeniusEquiv K 2).injective
  unfold pair
  rw [RingEquiv.apply_symm_apply]
  exact (sq x).symm

theorem pair_com (x y : K) : pair x y = pair y x := by unfold pair; rw [mul_comm]
@[simp] theorem pair_add (x y z : K) : pair (x+y) z = pair x z + pair y z := by
  simp [pair,add_mul]
@[simp] theorem pair_sum (x y z : K) : pair x (y+z) = pair x y + pair x z := by
  simp [pair,mul_add]
@[simp] theorem pair_l (x : K) : pair 0 x = 0 := by simp [pair]
@[simp] theorem pair_r (x : K) : pair x 0 = 0 := by simp [pair]

variable (S : K ≃ₗ[F] K)
def delta (x y : K) := pair (S x) (S y) + S (pair x y)

@[ext] structure Twist (S : K ≃ₗ[F] K) where
  x : K
  z : K

instance : Add (Twist S) := ⟨fun u v => ⟨u.x+v.x,u.z+v.z+delta S u.x v.x⟩⟩
instance : Zero (Twist S) := ⟨⟨0,0⟩⟩
instance : Neg (Twist S) := ⟨id⟩
@[simp] theorem tx (u v : Twist S) : (u+v).x = u.x+v.x := rfl
@[simp] theorem tz (u v : Twist S) : (u+v).z = u.z+v.z+delta S u.x v.x := rfl
omit [Fintype K] in @[simp] theorem t0 : (0 : Twist S).x = 0 := rfl
omit [Fintype K] in @[simp] theorem t1 : (0 : Twist S).z = 0 := rfl
omit [Fintype K] in @[simp] theorem tn (u : Twist S) : -u = u := rfl
instance : AddCommGroup (Twist S) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp [delta] <;> abel
  zero_add a := by ext <;> simp [delta]
  add_zero a := by ext <;> simp [delta]
  neg_add_cancel a := by ext <;> simp [delta,CharTwo.add_self_eq_zero]
  add_comm a b := by ext <;> simp [delta,pair_com b.x a.x,pair_com (S b.x) (S a.x)] <;> abel

theorem refinement :
    ∃ R : K → K, R 0 = 0 ∧ ∀ x y, R (x+y) = R x + R y + delta S x y := by
  let _ : Module F (Twist S) := AddCommGroup.zmodModule (n := 2) (fun u => by
    rw [two_nsmul]; exact neg_add_cancel u)
  let p : Twist S →+ K := ⟨⟨Twist.x,rfl⟩,fun _ _ => rfl⟩
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective (p.toZModLinearMap 2)
    (LinearMap.range_eq_top.mpr fun x => ⟨⟨x,0⟩,rfl⟩)
  have e (x : K) : (g x).x = x := DFunLike.congr_fun hg x
  refine ⟨fun x => (g x).z,by simp,fun x y => ?_⟩
  simp only [map_add]
  change (g x).z+(g y).z+delta S (g x).x (g y).x = _
  rw [e,e]
end TwoProfiles
