module

public import Proofs.Geo.Index

/-! Recovering every torsion relation from the rows of the maximal minor. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Front

open BoundaryMinors

variable [DecidableEq I] [DecidableEq J] [Nonempty I]
  {B : Matrix I J ℤ} {s : Fin n → I} {c : J → Option (Fin n)}

lemma drop (e : (minor B s c).det ≠ 0) (v : ¬ feasible B 0 (n+1)) (x : I → ℤ)
    (r : ℤ) (u : r ≠ 0) (y : J → ℤ) (h : r • x = B *ᵥ y)
    (t : x ∘ s ∈ (minor B s c).mulVecLin.range) :
    ∃ z, x = B *ᵥ z := by
  obtain ⟨w,g⟩ := t
  let z := paint c *ᵥ w
  have p := annihilate e v (x-B *ᵥ z) (fun i => by
    have d : x (s i) = (minor B s c *ᵥ w) i := (congrFun g i).symm
    rw [Pi.sub_apply,d,sub_eq_zero]
    unfold z
    rw [mulVec_mulVec]
    rfl) r u (y-r • z) (by rw [smul_sub,h,mulVec_sub,mulVec_smul])
  exact ⟨z,sub_eq_zero.mp p⟩

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
lemma pick_minor (B : Matrix I J ℤ) :
    ∃ (n : ℕ) (s : Fin n → I) (c : J → Option (Fin n)),
      (minor B s c).det ≠ 0 ∧ n ≤ Fintype.card I ∧ ¬ feasible B 0 (n+1) := by
  let u := (range (Fintype.card I+1)).filter (feasible B 0)
  have incl (k : ℕ) (e : feasible B 0 k) : k ∈ u :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (feasible_size e)),e⟩
  have nu : u.Nonempty := ⟨0,incl 0 ⟨Fin.elim0,fun _ => none,.inl rfl,by simp⟩⟩
  obtain ⟨n,hg,mx⟩ := u.exists_max_image id nu
  have e := (mem_filter.mp hg).2
  have le := feasible_size e
  obtain ⟨s,c,_,nz⟩ := e
  exact ⟨n,s,c,nz,le,fun e => Nat.not_succ_le_self n (mx (n+1) (incl _ e))⟩

end Front

end CapVolume
