module

public import Proofs.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace ZeroSeminorm

noncomputable section

open Filter Topology

abbrev Exponent := ↥(Set.Ioo (0 : ℝ) 1)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Divide by the growth scale attached to the largest exponent. -/
theorem smaller {u : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : Tendsto (fun j => u j * ((j:ℝ)+1) ^ (-a)) atTop (𝓝 1)) :
    Tendsto (fun j => u j * ((j:ℝ)+1) ^ (-b)) atTop (𝓝 0) := by
  have hn : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := hu.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp hn)
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  rw [Function.comp_apply, mul_assoc, ← Real.rpow_add (by positivity),
    show -a + -(b - a) = -b by abel]

theorem bounded_decay {u : ℕ → ℝ} {b M : ℝ} (hb : 0 < b) (hu : ∀ j, |u j| ≤ M) :
    Tendsto (fun j => u j * ((j:ℝ)+1) ^ (-b)) atTop (𝓝 0) := by
  have hn : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := M)).mul ((tendsto_rpow_neg_atTop hb).comp hn)
  rw [mul_zero] at h
  refine squeeze_zero_norm (fun j => ?_) h
  rw [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (show 0 ≤ ((j:ℝ)+1) ^ (-b) by positivity)]
  exact mul_le_mul_of_nonneg_right (hu j) (by positivity)

/-- Period functionals bounded on each coboundary separately detect independence
in the unreduced quotient. Neither the functionals nor their bounds need be uniform. -/
theorem periods_independent (B : Submodule ℝ E) (L : ℕ → E →ₗ[ℝ] ℝ)
    (x : Exponent → E)
    (hB : ∀ z ∈ B, ∃ M : ℝ, ∀ j, |L j z| ≤ M)
    (hx : ∀ r, Tendsto (fun j => L j (x r) * ((j:ℝ)+1) ^ (-(r:ℝ))) atTop (𝓝 1)) :
    LinearIndependent ℝ (fun r => B.mkQ (x r)) := by
  classical
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hgi
  let t := s.filter (fun r => g r ≠ 0)
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hgi⟩⟩
  let k := t.max' ht
  have hk : k ∈ t := t.max'_mem ht
  let z := ∑ r ∈ t, g r • x r
  have hz : z ∈ B := by
    apply (Submodule.Quotient.mk_eq_zero B).mp
    change B.mkQ z = 0
    simp only [z,map_sum,map_smul]
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ s) ?_) he
    intro r hr hr'
    have hgr : g r = 0 := by
      by_contra h
      exact hr' (Finset.mem_filter.mpr ⟨hr,h⟩)
    rw [hgr,zero_smul]
  obtain ⟨M,hM⟩ := hB z hz
  have hz0 := bounded_decay (u := fun j => L j z) k.property.1 hM
  have hz1 : Tendsto (fun j => L j z * ((j:ℝ)+1) ^ (-(k:ℝ))) atTop (𝓝 (g k)) := by
    let a := fun r => if r = k then g r else 0
    have ha : ∑ r ∈ t, a r = g k := (Finset.sum_ite_eq' t k g).trans (ite_eq_left hk)
    rw [← ha]
    simp only [z,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,mul_assoc]
    refine tendsto_finsetSum (f := fun r j => g r * (L j (x r) *
      ((j:ℝ)+1) ^ (-(k:ℝ)))) t ?_
    intro r hr
    by_cases hrk : r = k
    · subst r
      simpa [a] using ((tendsto_const_nhds (x := g k)).mul (hx k))
    · have hlt : (r:ℝ) < k := lt_of_le_of_ne (t.le_max' r hr)
        (fun h => hrk (Subtype.ext h))
      simpa [a,hrk] using ((tendsto_const_nhds (x := g r)).mul (smaller hlt (hx r)))
  exact (Finset.mem_filter.mp hk).2 (tendsto_nhds_unique hz1 hz0)

end
end ZeroSeminorm
