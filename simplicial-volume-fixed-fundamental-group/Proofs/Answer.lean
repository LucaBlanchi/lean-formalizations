module

public import Proofs.FiniteColumns
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace DenseSpectrum

open Set

variable {G : Type*} [Group G]

omit [Group G] in
theorem FiniteColumns.add {f g : G → G → ℝ} (hf : FiniteColumns f) (hg : FiniteColumns g) :
    FiniteColumns (f + g) := by
  intro y
  refine (((hf y).prod (hg y)).image (fun p => p.1 + p.2)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨(f x y,g x y),⟨mem_range_self x,mem_range_self x⟩,rfl⟩

omit [Group G] in
theorem FiniteColumns.smul {f : G → G → ℝ} (hf : FiniteColumns f) (a : ℝ) :
    FiniteColumns (a • f) := by
  intro y
  refine ((hf y).image (fun z => a • z)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,mem_range_self x,rfl⟩

def weakIntegral (G : Type*) [Group G] : Set (G → G → ℝ) :=
  {f | ∃ b : G → G → ℤ, Cocycle b ∧ (∀ y, ∃ M : ℤ, ∀ x, |b x y| ≤ M) ∧
     ∀ x y, f x y = (b x y : ℝ)}

theorem span_finite {f : G → G → ℝ} (h : f ∈ Submodule.span ℝ (weakIntegral G)) :
    FiniteColumns f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨b,_,h,hb⟩ := h
    intro y
    obtain ⟨M, hm⟩ := h y
    refine ((finite_Icc (-M) M).image (fun i : ℤ => (i:ℝ))).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨b x y,abs_le.mp (hm x),(hb x y).symm⟩
  | zero =>
    intro y
    exact (finite_singleton (0:ℝ)).subset (range_subset_iff.mpr (fun _ => rfl))
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul a _ _ hx => exact hx.smul a

end DenseSpectrum
