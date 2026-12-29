module

public import Proofs.Cup

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open Module

def cupLeft (a : cocycles R X d) (e : ℕ) :
    cocycles R X e →ₗ[R] cocycles R X (d+e) where
  toFun b := ⟨fun x => a.val (front d x) * b.val (back e x), by
    obtain ⟨u,hu⟩ := cup_exists a b
    rw [← funext hu]
    exact u.property⟩
  map_add' b c := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' t b := Subtype.ext (funext fun x => mul_left_comm _ t _)

theorem cupRight_exact (a : cocycles R X d) (e : ℕ) (b : cocycles R X e)
    (hb : b ∈ coboundaries R X e) :
    cupLeft a e b ∈ coboundaries R X (d+e) := by
  cases e with
  | zero =>
    have hz : b.val = 0 := (Submodule.mem_bot R).mp hb
    rw [show b = 0 by exact Subtype.ext hz,map_zero]
    exact zero_mem _
  | succ e =>
    obtain ⟨v,hv⟩ : ∃ v, δ R v = b.val := hb
    let w : X _⦋d+e⦌ → R := fun x => a.val (front d x) * v (back e x)
    have hw : δ R w = (-1:R)^d • (cupLeft a (e+1) b).val := by
      funext x
      have ha : ∀ y, δ R a.val y = 0 := a.property
      exact (leibniz a.val v x rfl).trans (by rw [ha,hv,zero_smul,zero_add];rfl)
    have hm : (-1:R)^d • cupLeft a (e+1) b ∈ coboundaries R X (d+e.succ) := ⟨w,hw⟩
    obtain ⟨r, hr⟩ := (IsUnit.pow d (IsUnit.neg (isUnit_one (M := R)))).exists_left_inv
    have hh := Submodule.smul_mem _ r hm
    rwa [smul_smul,hr,one_smul] at hh

def multiplication (a : cocycles R X d) (e : ℕ) :
    Cohomology R X e →ₗ[R] Cohomology R X (d+e) :=
  (coboundaries R X e).liftQ ((coboundaries R X (d+e)).mkQ.comp (cupLeft a e))
    (fun b hb => (Submodule.Quotient.mk_eq_zero _).mpr (cupRight_exact a e b hb))

theorem multiply_kernel (A : X.Subcomplex) (α : homology K A m)
    (a : cocycles K X d) (β : homology K A (m-d)) (h : d+e ≤ m)
    (hc : cap A (representative A α) d a = β.val)
    (hd : Dualizing A (representative A α)) :
    ((coboundaries K X (d+e)).mkQ.comp (cupLeft a e)).ker =
      (cap A (representative A β) e).ker := by
  ext b
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  let c := representative A α
  have hh : cap A c (d+e) (cupLeft a e b) = 0 ↔
      cap A (representative A β) e b = 0 := by
    change evalCap A c _ (m-(d+e)) = 0 ↔ evalCap A _ _ (m-d-e) = 0
    rw [Nat.sub_sub]
    rw [evalCap_assoc A c a b _ (fun _ => rfl) β hc (by omega : d+e+(m-(d+e))=m)]
  rw [← hh]
  exact ⟨fun he => LinearMap.mem_ker.mp (cap_kills_exacts A c (represents A α).1 _ h he),
    hd _ h _⟩

end
end CapVolume
