module

public import Proofs.Geo.Orientation
public import Proofs.Singular

/-! The boundary matrix of a finite simplicial chain, allowing repetitions. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

def incidence (X : SSet.{u}) (m : ℕ) : Matrix (X _⦋m+1⦌) (X _⦋m⦌) ℤ :=
  BoundaryMinors.alternating (m+1) fun x i => face i x

lemma incidence_cast (x : X _⦋m+1⦌) (j : X _⦋m⦌) :
    (incidence X m x j : R) = boundary R x j := by
  simp only [incidence,BoundaryMinors.alternating,of_apply,Int.cast_sum,
    boundary,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : face i x = j <;> simp [e,BoundaryMinors.dot]

def pack (s : I → X _⦋m⦌) (x : I → R) : Chains R X m :=
  ∑ i, Finsupp.single (s i) (x i)

lemma unpack (c : Chains R X m) :
    pack (fun i : c.support => i.val) (fun i => c i.val) = c := by
  rw [pack,univ_eq_attach]
  exact (sum_attach c.support (fun i => Finsupp.single i (c i))).trans (Finsupp.sum_single c)

lemma pack_change (s : I → X _⦋m⦌) (x : I → ℤ) :
    castTo R (pack s x) = pack s (fun i => (x i : R)) := by
  simp [castTo,pack]

lemma packed (s : I → X _⦋m+1⦌) (x : I → R) :
    RelativeCycle ⊥ (pack s x) ↔ ∀ j, ∑ i, x i * (incidence X m (s i) j : R) = 0 := by
  rw [absolute,Finsupp.ext_iff]
  simp [pack,bd,Finsupp.finsetSum_apply,incidence_cast]

lemma pack_count (s : I → X _⦋m⦌) (x : I → R) :
    (pack s x).support.card ≤ Fintype.card I := by
  have t : (pack s x).support ⊆ univ.image s := by
    intro i h
    by_contra e
    apply Finsupp.mem_support_iff.mp h
    rw [pack,Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j hj => Finsupp.single_eq_of_ne
      (fun a => e (mem_image.mpr ⟨j,hj,a.symm⟩))
  exact (card_le_card t).trans (card_image_le.trans (le_of_eq card_univ))

lemma pack_rel (y : I → ℤ) (x : I → R) :
    (∑ i, x i * (y i:R)) = ∑ i, y i • x i := by
  simp [zsmul_eq_mul,mul_comm]

end Degree

end CapVolume
