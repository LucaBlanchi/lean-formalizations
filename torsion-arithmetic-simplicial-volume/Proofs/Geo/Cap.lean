module

public import Proofs.Geo.Cancellation

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
  {m n d q : ℕ}

theorem classOf_sub (R : Type v) [CommRing R] (A : X.Subcomplex) {x : X _⦋d⦌}
    (hx : x ∈ A.obj _) : classOf R A x = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, rfl⟩)

theorem classOf_closed (R : Type v) [CommRing R] (A : X.Subcomplex) (d : ℕ) :
    Closed R (classOf (d := d) R A) := by
  intro x
  have h : (relations R A d).mkQ (boundary R x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_sup_right (Submodule.subset_span ⟨x, rfl⟩))
  simp only [boundary, map_sum, map_smul] at h
  exact h

theorem cycle_test (A : X.Subcomplex) (c : Chains R X (n+1)) (hc : RelativeCycle A c)
    (g : X _⦋n⦌ → V) (hg : ∀ x ∈ A.obj _, g x = 0) :
    ∑ j : c.support, c j • (∑ i ∈ range (n+2), (-1:R)^i • g (face i j.val)) = 0 := by
  let L := Finsupp.linearCombination R g
  have hz : subchains R A n ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [L, Finsupp.linearCombination_single, one_smul, hg x hx]
  have h := LinearMap.mem_ker.mp (hz (show ∑ j : c.support, c j • boundary R j.val ∈
      subchains R A n from hc))
  simp only [L, boundary, map_sum, map_smul, Finsupp.linearCombination_single, one_smul] at h
  exact h

theorem lower_zero (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d e : ℕ) (hde : d < e) (hem : e ≤ m) (hp : d % 2 = e % 2)
    (a : cocycles R X d) : readBack A c (m-e) (word c d a) = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    let q := n+1-e
    let b := classOf (d := q) R A
    let g : X _⦋n⦌ → ModBoundaries R A q := fun x => a.val (front d x) • b (back q x)
    have hg : ∀ x ∈ A.obj _, g x = 0 := by
      intro x hx
      have hh : back q x ∈ A.obj _ := A.map (segment q n (n-q)).op hx
      unfold g b
      rw [classOf_sub R A hh, smul_zero]
    have h := cycle_test A c hc g hg
    let k := (e-d-2)/2
    have hk : n+1 = d + (2*k+2) + q := by unfold k q; omega
    have ha : Closed R a.val := a.property
    have hb : Closed R b := classOf_closed _ _ _
    simp only [g, cancel_on_simplex _ _ ha hb _ k hk] at h
    apply (IsUnit.smul_eq_zero (IsUnit.pow d (IsUnit.neg (isUnit_one (M := R))))).mp
    change (-1:R)^d • ∑ j : c.support, (c j * a.val (front d j.val)) • b (back q j.val) = 0
    rw [smul_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    rw [mul_smul, smul_comm ((-1:R)^d) (c j)]

end
end CapVolume
