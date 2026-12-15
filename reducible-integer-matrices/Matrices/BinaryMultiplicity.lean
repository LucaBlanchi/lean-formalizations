module

public import Matrices.BinaryConvolution

@[expose] public section


namespace Matrices
open Submodule Finset
noncomputable section
variable {n : ℕ}

open scoped Classical in
theorem binaryPairs_fiber {X : ℝ} {p : PlanePair n} (hp : p ∈ binaryPairs n X)
    (hs : BinaryStrict p.1 p.2) :
    ((binaryPairs n X).filter (fun q => binarySpan q = binarySpan p)).card = 4 := by
  obtain ⟨hu,hv,_,hx⟩ := mem_binaryPairs.mp hp
  have he : (((binaryPairs n X).filter (fun q => binarySpan q = binarySpan p)) :
      Set (PlanePair n)) = binaryBases (binarySpan p) := by
    ext q
    rw [mem_coe,mem_filter,mem_binaryPairs]
    constructor
    · exact fun h => ⟨h.1.2.2.1,h.2⟩
    · rintro ⟨hr,hh⟩
      have ht : binarySpan q ≤ euclideanIntegerLattice n := by
        rw [show binarySpan q = binarySpan p from hh]
        exact span_le.mpr (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))
      exact ⟨⟨ht (subset_span (by simp)),ht (subset_span (by simp)),hr,
        (binaryArea_eq_of_span hr.area_pos hh).le.trans hx⟩,hh⟩
  rw [← Set.ncard_coe_finset,he]
  exact hs.four_bases

theorem binary_pair_sandwich (X : ℝ) (w : Submodule ℚ (Fin n → ℚ) → ℝ)
    (hw : ∀ W, 0 ≤ w W) (f g : PlanePair n → ℝ)
    (hf : ∀ p ∈ binaryPairs n X, f p = w (binaryPlane p))
    (hg : ∀ p ∈ binaryPairs n X, 0 ≤ g p ∧ g p ≤ f p ∧ (g p ≠ 0 → BinaryStrict p.1 p.2)) :
    (∑ p ∈ binaryPairs n X, g p) ≤ 4 * latticeWeight w X ∧
    4 * latticeWeight w X ≤ 4 * (∑ p ∈ binaryPairs n X, f p) - 3 * (∑ p ∈ binaryPairs n X, g p) := by
  classical
  have hm : ∀ p ∈ binaryPairs n X, binarySpan p ∈ binaryLattices n X :=
    fun p hp => Finset.mem_image_of_mem _ hp
  let S := fun L : PlaneLattice n => (binaryPairs n X).filter (fun p => binarySpan p = L)
  have hh (L : PlaneLattice n) (hl : L ∈ binaryLattices n X) :
      (∑ p ∈ S L, g p) ≤ 4 * w (latticePlane L) ∧
      4 * w (latticePlane L) ≤ 4 * (∑ p ∈ S L, f p) - 3 * (∑ p ∈ S L, g p) := by
    have he : (∑ p ∈ S L, f p) = (S L).card * w (latticePlane L) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      rw [hf p h,← h',latticePlane_binarySpan]
    have hn := hw (latticePlane L)
    by_cases h : ∃ p ∈ S L, g p ≠ 0
    · obtain ⟨p,hp,hz⟩ := h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      have hh' : (S L).card = 4 := by
        rw [← h₂]
        exact binaryPairs_fiber h₁ ((hg p h₁).2.2 hz)
      rw [hh',Nat.cast_ofNat] at he
      have hgf : (∑ q ∈ S L, g q) ≤ ∑ q ∈ S L, f q :=
        sum_le_sum (fun q hq => (hg q (mem_filter.mp hq).1).2.1)
      constructor <;> linarith
    · push Not at h
      have ht : 1 ≤ ((S L).card : ℝ) := by
        obtain ⟨p,hp,he'⟩ := mem_image.mp hl
        exact_mod_cast (show 1 ≤ (S L).card from card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,he'⟩⟩)
      rw [sum_eq_zero h,he]
      constructor <;> nlinarith
  rw [← sum_fiberwise_of_maps_to hm f,← sum_fiberwise_of_maps_to hm g,
    latticeWeight,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  exact ⟨sum_le_sum (fun L hl => (hh L hl).1),sum_le_sum (fun L hl => (hh L hl).2)⟩

end
end Matrices
