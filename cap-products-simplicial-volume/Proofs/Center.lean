module

public import Proofs.Definitions

@[expose] public section

open Finset
namespace CapVolume

noncomputable section

universe u
variable {p : ℕ} [Fact p.Prime] {ι : Type u}

/-- Each residue class is a translate of the image of multiplication by p. -/
theorem divided_residue (x : ℤ_[p]) (r : ZMod p) (h : PadicInt.toZMod x = r) :
    ∃ y : ℤ_[p], x - (r.val : ℤ_[p]) = p * y := by
  apply Ideal.mem_span_singleton.mp
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
    h, map_natCast, ZMod.natCast_zmod_val, sub_self]

/-- Deterministic replacement for Haar averaging on a finite sample. In
a residue class of maximal weight, divide differences by p and recurse.
If that class contains the entire sample, its representative already works. -/
theorem center (s : Finset ι) (x : ι → ℤ_[p]) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ t : ℤ_[p], ((p:ℝ)+1) * (∑ i ∈ s, w i * ‖x i - t‖) ≤ (p:ℝ) * ∑ i ∈ s, w i := by
  classical
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp' : (0:ℝ) < p := by linarith
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    let f := fun i => PadicInt.toZMod (x i)
    let weight := fun r => ∑ i ∈ s.filter (fun i => f i = r), w i
    obtain ⟨r, _, hr⟩ := exists_max_image univ weight univ_nonempty
    let T := s.filter (fun i => f i = r)
    let U := s.filter (fun i => f i ≠ r)
    let a : ℤ_[p] := r.val
    have hr' : ∑ i ∈ s, w i ≤ (p:ℝ) * ∑ i ∈ T, w i := by
      have h := sum_le_sum (s := univ) (fun r' h => hr r' h)
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
      rw [← sum_fiberwise s f w]
      exact h
    have hv (i : ι) : ∃ y : ℤ_[p], i ∈ T → x i - a = p * y := by
      by_cases h : i ∈ T
      · obtain ⟨y,hy⟩ := divided_residue (x i) r (mem_filter.mp h).2
        exact ⟨y,fun _ => hy⟩
      · exact ⟨0,fun h' => (h h').elim⟩
    choose y hy using hv
    have hpNorm (z : ℤ_[p]) : (p:ℝ) * ‖(p:ℤ_[p]) * z‖ = ‖z‖ := by
      rw [norm_mul, PadicInt.norm_p, ← mul_assoc, mul_inv_cancel₀ hp'.ne', one_mul]
    by_cases hT : T = s
    · refine ⟨a, ?_⟩
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [hy i (hT.symm ▸ hi), mul_left_comm, mul_comm (p:ℝ) (w i)]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply le_of_mul_le_mul_left _ hp'
      rw [mul_left_comm, hpNorm]
      have h := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (y i)) (by linarith : 0 ≤ (p:ℝ)+1)
      nlinarith
    · obtain ⟨z,hz⟩ := ih T (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, hT⟩) y
      let t := a + (p:ℤ_[p]) * z
      let g := fun i => w i * ‖x i - t‖
      have ht : (p:ℝ) * (∑ i ∈ T, g i) = ∑ i ∈ T, w i * ‖y i - z‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        unfold g t
        rw [← sub_sub, hy i hi, ← mul_sub, mul_left_comm, hpNorm]
      have hlow : ((p:ℝ)+1) * (∑ i ∈ T, g i) ≤ ∑ i ∈ T, w i := by
        apply le_of_mul_le_mul_left _ hp'
        rw [mul_left_comm, ht]
        exact hz
      have hhigh : (∑ i ∈ U, g i) ≤ ∑ i ∈ U, w i :=
        sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (PadicInt.norm_le_one (x i-t)))
      refine ⟨t, ?_⟩
      have hsplit (l : ι → ℝ) : ∑ i ∈ T, l i + ∑ i ∈ U, l i = ∑ i ∈ s, l i :=
        sum_filter_add_sum_filter_not s (fun i => f i = r) l
      change ((p:ℝ)+1) * (∑ i ∈ s, g i) ≤ _
      rw [← hsplit g, ← hsplit w, mul_add, mul_add (p:ℝ)]
      rw [← hsplit w] at hr'
      have hhigh' := mul_le_mul_of_nonneg_left hhigh (by linarith : 0 ≤ (p:ℝ)+1)
      linarith only [hlow, hr', hhigh']

end
end CapVolume
