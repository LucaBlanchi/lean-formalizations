module

public import Proofs.LocalComplex

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

namespace Transport
variable (S : Transport X R t)

theorem kills_exacts (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d : ℕ) (hd : d ≤ m) : S.localCob d ≤ (S.capL A c d).ker := by
  cases d with
  | zero =>
    intro a ha
    have hz : a.val = 0 := (Submodule.mem_bot R).mp ha
    rw [show a = 0 by exact Subtype.ext hz]
    exact zero_mem _
  | succ d =>
    cases m with
    | zero => omega
    | succ n =>
      intro a ha
      obtain ⟨a', ha'⟩ : ∃ a', S.diff d a' = a.val := ha
      let q := n+1-(d+1)
      let b := S.cls (q := q) A
      have hg : ∀ x ∈ A.obj _, S.pair (n := n) a' b x = 0 :=
        fun _ hx => S.pair_sub A a' hx
      have h := cycle_test A c hc _ hg
      have hb : ∀ x : X _⦋n+1⦌, S.pair a' (S.dualDiff b) x = 0 :=
        fun _ => S.cls_closed _ _ _
      simp only [S.leibniz a' b _ (by unfold q; omega : d+q=n), hb, smul_zero, add_zero, ha'] at h
      rw [LinearMap.mem_ker, capL, LinearMap.comp_apply, S.read_eval]
      exact h

theorem hits_cycles (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d : ℕ) (hd : d ≤ m) (a : (S.diff d).ker) :
    S.capL A c d a ∈ S.localHomology A (m-d) := by
  let z := fun q => ∑ j : c.support, c j • Finsupp.single (back q j.val)
    (S.go j.val 0 (m-q) (a.val (front d j.val)))
  refine Submodule.mem_map.mpr ⟨z (m-d), ?_, ?_⟩
  · generalize hq : m-d = r
    cases r with
    | zero => exact Submodule.mem_top
    | succ q =>
      cases m with
      | zero => omega
      | succ n =>
        let b := fun y : X _⦋q⦌ => (localSub R t A q).mkQ.comp
          (Finsupp.lsingle (M := Fin t → R) y)
        have hg : ∀ x ∈ A.obj _, S.pair (n := n) a.val b x = 0 := by
          intro x hx
          have hh : back q x ∈ A.obj _ := A.map (segment q n (n-q)).op hx
          apply (Submodule.Quotient.mk_eq_zero _).mpr
          exact Submodule.subset_span ⟨_, hh, _, rfl⟩
        have h := cycle_test A c hc _ hg
        have ha : S.diff d a.val = 0 := LinearMap.mem_ker.mp a.property
        have hh : ∀ x : X _⦋n+1⦌, S.pair (S.diff d a.val) b x = 0 := by
          intro x
          simp [pair, ha]
        simp only [S.leibniz a.val b _ (by omega : d+q=n), hh, zero_add] at h
        rw [localCycles, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
        change (localSub R t A q).mkQ _ = 0
        apply (IsUnit.smul_eq_zero (IsUnit.pow d (IsUnit.neg (isUnit_one (M := R))))).mp
        simp only [z, map_sum, map_smul, Finsupp.lsum_single, smul_sum]
        refine Eq.trans (sum_congr rfl fun j _ => ?_) h
        rw [smul_comm ((-1:R)^d) (c j)]
        simp only [pair, dualDiff, edge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
          map_smul, b, LinearMap.comp_apply]
  · rw [capL, LinearMap.comp_apply, S.read_eval]
    unfold z
    rw [map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _

def capMap (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d : ℕ) (hd : d ≤ m) : S.LocalCohomology d →ₗ[R] S.localHomology A (m-d) :=
  (S.localCob d).liftQ
    ((S.capL A c d).codRestrict _ (S.hits_cycles A c hc d hd))
    (by
      intro a ha
      apply LinearMap.mem_ker.mpr
      exact Subtype.ext (LinearMap.mem_ker.mp (S.kills_exacts A c hc d hd ha)))

/-- The twisted cap image used below is exactly that of the induced cap
operator, regardless of the chosen representative. -/
theorem descends (A : X.Subcomplex) (α : homology R A m) (d : ℕ) (hd : d ≤ m) :
    ∃ f : S.LocalCohomology d →ₗ[R] S.localHomology A (m-d),
      (∀ c : Chains R X m, (relations R A m).mkQ c = α.val →
        ∀ a : (S.diff d).ker, (f ((S.localCob d).mkQ a)).val = S.capL A c d a) ∧
      f.range.map (S.localHomology A (m-d)).subtype = S.image A α d := by
  let f := S.capMap A _ (represents A α).1 d hd
  refine ⟨f, ?_, ?_⟩
  · intro c h a
    rw [S.capL_congr A c _ (h.trans (represents A α).2.symm) d hd]
    rfl
  · rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top _
          (Submodule.range_mkQ (S.localCob d))]
    rfl

end Transport

end
end CapVolume
