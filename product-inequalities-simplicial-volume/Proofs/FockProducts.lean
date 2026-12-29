module

public import Proofs.FockDescent

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain Filter Topology
noncomputable section

variable {K : Family} {k : ℕ}

theorem scaled_fold {f : ℕ → Co K 3} (h : ∀ i < k, Closed (f i)) {t : ℕ → ℝ}
    (ht : ∀ i < k, 0 < t i) (b : ∀ i < k, BoundedBy (f i) (t i)) :
    BoundedBy (folded f k) (√(squareConstant k) * ∏ i ∈ range k, t i) := by
  let g (i : ℕ) := (t i)⁻¹ • f i
  have H (i : ℕ) (hi : i < k) : Closed (g i) := by intro x;simp [g,h i hi x]
  have B (i : ℕ) (hi : i < k) : BoundedBy (g i) 1 := by
    intro x
    rw [show g i = (t i)⁻¹ • f i by rfl,LinearMap.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr (ht i hi)),inv_mul_le_iff₀ (ht i hi),mul_one]
    exact b _ hi _
  intro z
  have E := Real.le_sqrt_of_sq_le (show |folded g k (basis z)|^2 ≤ squareConstant k by
    rw [sq_abs];exact folded_bound H B z)
  have he : folded g k = (∏ i ∈ range k, t i)⁻¹ • folded f k := by
    unfold g;rw [folded_scale,prod_inv_distrib]
  have P : 0 < ∏ i ∈ range k, t i := prod_pos fun i hi => ht i (mem_range.mp hi)
  rw [he,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr P),
    inv_mul_le_iff₀ P,mul_comm _ (Real.sqrt _)] at E
  exact E

theorem cups_eps {f : ℕ → Co K 3} (h : ∀ i < k, Closed (f i)) (b : ∀ i < k, bounded (f i))
    {ε : ℝ} (pos : 0 < ε) : classNorm (cups f k) ≤
      √(squareConstant k) * ∏ i ∈ range k, (classNorm (f i) + ε) := by
  classical
  let t (i : ℕ) := classNorm (f i) + ε
  have ht (i : ℕ) (_ : i < k) : 0 < t i := add_pos_of_nonneg_of_pos (seminorm_nonneg _) pos
  have H (i : ℕ) : ∃ g, i < k → sameClass g (f i) ∧ BoundedBy g (t i) := by
    by_cases c : i < k
    · obtain ⟨g,e,a⟩ := bounds.higher (b i c) (lt_add_of_pos_right _ pos)
      exact ⟨g,fun _ => ⟨e,a⟩⟩
    exact ⟨0,fun h => (c h).elim⟩
  choose g hg using H
  have eg (i : ℕ) (hi : i < k) := (hg i hi).1
  have bg (i : ℕ) (hi : i < k) := (hg i hi).2
  have cg (i : ℕ) (hi : i < k) := (eg i hi).closed (h i hi)
  have B (i : ℕ) (hi : i < k) : bounded (g i) := ⟨t i,(ht i hi).le,bg i hi⟩
  exact csInf_le (show BddBelow (bounds (cups f k)) from ⟨0,fun _ h => h.1⟩)
    ⟨mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun i hi => (ht i (mem_range.mp hi)).le),
      _,folded_eq h b eg B,scaled_fold cg ht bg⟩

theorem cups_bound {f : ℕ → Co K 3} (h : ∀ i < k, Closed (f i)) (b : ∀ i < k, bounded (f i)) :
    classNorm (cups f k) ≤ √(squareConstant k) * ∏ i ∈ range k, classNorm (f i) := by
  let R (ε : ℝ) := √(squareConstant k) * ∏ i ∈ range k, (classNorm (f i) + ε)
  have hc : Continuous R := continuous_const.mul (continuous_finsetProd _ fun _ _ =>
    continuous_const.add continuous_id)
  have H := ge_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), classNorm (cups f k) ≤ R ε from
      eventually_mem_nhdsWithin.mono fun _ hε => cups_eps h b hε)
  simpa [R] using H

def familyProduct (f : ℕ → HB K 2) (k : ℕ) : HB K (2*k) :=
  Quotient.mk (relation K (2*k)) ⟨cups (fun i => (f i).out.val) k,
    cups_closed (fun i _ => (f i).out.property.1),cups_bounded (fun i _ => (f i).out.property.2)⟩

theorem family_cost (f : ℕ → HB K 2) (k : ℕ) :
    supCost (familyProduct f k) ≤ √(squareConstant k) * ∏ i ∈ range k, supCost (f i) := by
  have E (i : ℕ) : classNorm (f i).out.val = supCost (f i) :=
    congrArg supCost (Quotient.out_eq (f i))
  have H := cups_bound (f:=fun i => (f i).out.val) (k:=k)
    (fun i _ => (f i).out.property.1) (fun i _ => (f i).out.property.2)
  simp_rw [E] at H
  exact H

end
end ProductVolume.Singular
