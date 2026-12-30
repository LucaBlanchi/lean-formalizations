module

public import Proofs.Geo.Complex

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
  {m n d q : ℕ}

theorem exacts_le (R : Type v) [CommRing R] (X : SSet.{u}) (d : ℕ) :
    exacts R X d ≤ cocycles R X d := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    rintro _ ⟨a,rfl⟩
    exact δ_closed R a

theorem cap_kills_exacts (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d : ℕ) (hd : d ≤ m) : coboundaries R X d ≤ (cap A c d).ker := by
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
      obtain ⟨a', ha'⟩ : ∃ a', δ R a' = a.val := ha
      let q := n+1-(d+1)
      let b := classOf (d := q) R A
      let g : X _⦋n⦌ → ModBoundaries R A q := fun x => a' (front d x) • b (back q x)
      have hg : ∀ x ∈ A.obj _, g x = 0 := by
        intro x hx
        have hh : back q x ∈ A.obj _ := A.map (segment q n (n-q)).op hx
        unfold g b
        rw [classOf_sub R A hh, smul_zero]
      have h := cycle_test A c hc g hg
      have hb : ∀ y, δ R b y = 0 := classOf_closed _ _ _
      simp only [g, leibniz a' b _ (by unfold q; omega : d+q=n), hb, smul_zero, add_zero, ha'] at h
      rw [LinearMap.mem_ker]
      change ∑ j : c.support, (c j * a.val (front (d+1) j.val)) • b (back q j.val) = 0
      simp only [mul_smul, h]

/-- Class of a simplex modulo only the subcomplex, before quotienting by boundaries. -/
def relativeSimplex (R : Type v) [CommRing R] (A : X.Subcomplex) (x : X _⦋q⦌) :
    Chains R X q ⧸ subchains R A q :=
  (subchains R A q).mkQ (Finsupp.single x 1)

theorem cap_is_cycle (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d : ℕ) (hd : d ≤ m) (a : cocycles R X d) :
    cap A c d a ∈ homology R A (m-d) := by
  let z := fun q => ∑ j : c.support, (c j * a.val (front d j.val)) •
    (Finsupp.single (back q j.val) (1:R))
  refine Submodule.mem_map.mpr ⟨z (m-d), ?_, ?_⟩
  · generalize hq : m-d = t
    cases t with
    | zero => exact Submodule.mem_top
    | succ q =>
      cases m with
      | zero => omega
      | succ n =>
        let b := relativeSimplex (q := q) R A
        let g : X _⦋n⦌ → Chains R X q ⧸ subchains R A q :=
          fun x => a.val (front d x) • b (back q x)
        have hg : ∀ x ∈ A.obj _, g x = 0 := by
          intro x hx
          have hh : back q x ∈ A.obj _ := A.map (segment q n (n-q)).op hx
          have hb : b (back q x) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨_, hh, rfl⟩)
          unfold g
          rw [hb, smul_zero]
        have h := cycle_test A c hc g hg
        have ha : ∀ y, δ R a.val y = 0 := a.property
        simp only [g, leibniz a.val b _ (by omega : d+q=n), ha, zero_smul, zero_add] at h
        rw [cycles, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
        change (subchains R A q).mkQ _ = 0
        apply (IsUnit.smul_eq_zero (IsUnit.pow d (IsUnit.neg (isUnit_one (M := R))))).mp
        simp only [z, map_sum, map_smul, Finsupp.linearCombination_single, one_smul, smul_sum]
        refine Eq.trans (sum_congr rfl fun j _ => ?_) h
        rw [mul_smul, smul_comm ((-1:R)^d) (c j)]
        simp only [boundary, map_sum, map_smul, b, relativeSimplex, δ]
  · unfold z
    rw [map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _

/-- The induced cap product on cohomology and relative homology. -/
def capHom (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d : ℕ) (hd : d ≤ m) : Cohomology R X d →ₗ[R] homology R A (m-d) :=
  (coboundaries R X d).liftQ
    ((cap A c d).codRestrict _ (cap_is_cycle A c hc d hd))
    (by
      intro a ha
      apply LinearMap.mem_ker.mpr
      exact Subtype.ext (LinearMap.mem_ker.mp (cap_kills_exacts A c hc d hd ha)))

end
end CapVolume
