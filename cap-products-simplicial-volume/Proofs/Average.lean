module

public import Proofs.Norm

@[expose] public section

open scoped Simplicial
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m n d : ℕ}

theorem averaged_step (N : RingSeminorm R) (A : X.Subcomplex)
    (α : homology R A m) (h : d ≤ m) (β : homology R A (m-d)) (L : ℝ) (hL : 0 ≤ L)
    {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → cocycles R X d)
    (hc : ∀ t, cap A (representative A α) d (a t) = β.val)
    (hi : ∀ x, Integrable (fun t => N ((a t).val x)) μ)
    (he : ∀ x, ∫ t, N ((a t).val x) ∂μ ≤ L) :
    measuredVolume N A β ≤ L * measuredVolume N A α := by
  have hb (c : Chains R X m) (hh : (relations R A m).mkQ c = α.val) :
      measuredVolume N A β ≤ L * chainMass N A c := by
    let s := relativeSupport A c
    let g := fun (x : X _⦋m⦌) (t : Ω) => N (c x) * N ((a t).val (front d x))
    have hg : ∀ x ∈ s, Integrable (g x) μ := fun x _ => (hi _).const_mul _
    have hl : (fun _ : Ω => measuredVolume N A β) ≤ fun t => ∑ x ∈ s, g x t := by
      intro t
      refine cap_mass N A c (a t) β ?_
      rw [cap_congr A c _ (hh.trans (represents A α).2.symm) d h, hc]
    have hsum := integral_mono (integrable_const _) (integrable_finsetSum s hg) hl
    rw [integral_const, probReal_univ, one_smul, integral_finsetSum s hg] at hsum
    refine hsum.trans ?_
    rw [chainMass, mul_comm, sum_mul]
    refine sum_le_sum fun x _ => ?_
    unfold g
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (he _) (apply_nonneg _ _)
  rcases hL.eq_or_lt with heq|hp
  · simpa only [← heq, zero_mul] using hb _ (represents A α).2
  rw [← div_le_iff₀' hp]
  refine le_csInf ⟨_, representative A α, (represents A α).1, (represents A α).2, rfl⟩ ?_
  rintro _ ⟨c, _, hh, rfl⟩
  exact (div_le_iff₀' hp).mpr (hb c hh)

theorem averaged_bound (N : RingSeminorm R) (A : X.Subcomplex)
    (ls : List ℝ) (α : homology R A m) (γ : homology R A n)
    (p : AveragedPath.{u,v,w} N A ls α γ) :
    measuredVolume N A γ ≤ ls.prod * measuredVolume N A α ∧ 0 ≤ ls.prod := by
  induction p with
  | nil => simp
  | @cons ls m n d α β γ h L hL Ω _ μ _ a hc hi he _ ih =>
    rw [List.prod_cons]
    refine ⟨ih.1.trans ?_, mul_nonneg hL ih.2⟩
    rw [mul_comm L, mul_assoc]
    exact mul_le_mul_of_nonneg_left (averaged_step N A α h β L hL μ a hc hi he) ih.2

end
end CapVolume
