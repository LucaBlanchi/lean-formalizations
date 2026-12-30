module

public import Proofs.Geo.Pivot

/-! Stable diagonalization and a canonical sum of p-adic singular values. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

def Mass (D : Matrix I J ℚ_[p]) (s : ℝ) :=
  ∃ (L : Type) (_ : Fintype L) (z : L → ℚ_[p]), Smith D z ∧ ∑ i, ‖z i‖ = s

lemma exists_step (s : Finset I) (D : Matrix I J ℚ_[p]) (h : ∀ i j, D i j ≠ 0 → i ∈ s) :
    ∃ r, Mass D r := by
  induction s using Finset.strongInductionOn generalizing D with
  | _ s ih =>
    by_cases q : ∀ i j, D i j = 0
    · refine ⟨0,Empty,inferInstance,fun _ => 0,⟨?_,?_⟩,by simp⟩
      · exact ⟨0,0,fun i => i.elim,fun _ j => j.elim,fun i => i.elim⟩
      exact ⟨0,0,fun _ j => j.elim,fun i => i.elim,by simp [q]⟩
    push Not at q
    obtain ⟨a,b,t⟩ := q
    obtain ⟨⟨i,j⟩,_,w⟩ := exists_max_image (univ : Finset (I × J))
      (fun z => ‖D z.1 z.2‖) ⟨(a,b),mem_univ _⟩
    have e : D i j ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr t).trans_le (w (a,b) (mem_univ _)))
    have u (x y) (z : clear D i j x y ≠ 0) : x ∈ s.erase i := by
      refine mem_erase.mpr ⟨fun f => z (f.symm ▸ clear_row D i j e y),?_⟩
      by_contra g
      have l (b : J) : D x b = 0 := of_not_not fun v => g (h x b v)
      exact z (by simp [clear,l])
    obtain ⟨_,L,inst,z,g,_⟩ := ih _ (erase_ssubset (h i j e)) _ u
    exact ⟨_,_,inferInstance,_,restore D i j e (fun x y => w (x,y) (mem_univ _)) g,rfl⟩

lemma exists_mass (D : Matrix I J ℚ_[p]) : ∃! r, Mass D r := by
  obtain ⟨r,h⟩ := exists_step univ D (fun _ _ _ => mem_univ _)
  refine ⟨r,h,?_⟩
  rintro t ⟨L,_,z,g,rfl⟩
  obtain ⟨K,_,w,d,rfl⟩ := h
  exact le_antisymm (compare g d) (compare d g)

end Spectrum

end CapVolume
