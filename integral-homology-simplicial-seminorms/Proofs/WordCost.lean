module

public import Proofs.WordMass
public import Proofs.WordCode

@[expose] public section

namespace ZeroSeminorm.Words

open Digits Bar

/-- Rounding on the finite support costs at most one per entry, independent
of the scaling parameter. This avoids encoding rational chains. -/
theorem round_chain {α : Type} (x : Chain α) (d : ℕ) :
    ∃ z : α →₀ ℤ, ‖(d:ℝ) • x - real z‖ ≤ (Finsupp.support x).card := by
  let z := Finsupp.mapRange (fun t : ℝ => ⌊d*t⌋) (by simp) x
  let w : α →₀ ℝ := ((d:ℝ) • x - real z : Chain α)
  have he (i : α) : w i = d * (Finsupp.toFun x i) - ⌊d * (Finsupp.toFun x i)⌋ := by
    rfl
  have hs : w.support ⊆ Finsupp.support x := by
    intro i hi
    rw [Finsupp.mem_support_iff,he] at hi
    exact Finsupp.mem_support_iff.mpr (fun h => hi (by
      change Finsupp.toFun x i = 0 at h
      simp [h]))
  refine ⟨z,?_⟩
  change Finsupp.sum w (fun _ t => ‖t‖) ≤ _
  rw [Finsupp.sum_of_support_subset w hs (fun _ t => ‖t‖) (by simp)]
  calc
    _ ≤ ∑ _ ∈ Finsupp.support x, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [he,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (d * Finsupp.toFun x i)]
    _ = _ := by simp

variable {G : Type} [Group G] {n : ℕ}

theorem scaled_cost (x : Chains ℤ G n) (r : ℝ) :
    cost (real x) < r ↔
      ∃ (d : ℕ) (y : Chains ℤ G (n+1)), ‖real ((d+1) • x - lower G ℤ n y)‖ < (d+1:ℝ) * r := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ : ∃ u, ‖real x - bd G n u‖ < r := by
      by_contra! h'
      exact (le_cost _ _ h').not_gt h
    let B : ℝ := ‖bd G n‖ * (Finsupp.support u).card
    obtain ⟨d,hd⟩ := exists_nat_gt (B / (r - ‖real x - bd G n u‖))
    have L := (div_lt_iff₀ (sub_pos.mpr hu)).mp hd
    obtain ⟨y,hy⟩ := round_chain u (d+1)
    refine ⟨d,y,?_⟩
    rw [real_sub,real_copies,Nat.cast_add,Nat.cast_one,border_real]
    have W : ‖bd G n (((d:ℝ)+1) • u - real y)‖ ≤ B := by
      simp only [Nat.cast_add,Nat.cast_one] at hy
      exact ((bd G n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    rw [show ((d:ℝ)+1) • real x - bd G n (real y) =
      ((d:ℝ)+1) • (real x - bd G n u) + bd G n (((d:ℝ)+1) • u - real y) by
        rw [map_sub,map_smul,smul_sub];abel]
    refine (norm_add_le _ _).trans_lt ((add_le_add le_rfl W).trans_lt ?_)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith
  · rintro ⟨d,y,h⟩
    rw [real_sub,real_copies,Nat.cast_add,Nat.cast_one,border_real] at h
    have H : 0 < (d:ℝ)+1 := by positivity
    apply (cost_le _ (((d:ℝ)+1)⁻¹ • real y)).trans_lt
    apply lt_of_mul_lt_mul_left _ H.le
    rw [← Real.norm_of_nonneg H.le,← norm_smul, Real.norm_of_nonneg H.le,
      smul_sub,map_smul,smul_inv_smul₀ H.ne']
    exact h

theorem accepts_iff (A : Names G) (q : Query) :
    (∃ w, Accepts A q w) ↔
    cost (real (value A q.1.1 q.1.2)) < (q.2.1:ℝ)/(q.2.2+1:ℝ) := by
  rw [scaled_cost]
  have H : 0 < (q.2.2+1:ℝ) := by positivity
  constructor
  · rintro ⟨⟨d,y,z⟩,m,h⟩
    simp only [value_plus,value_copies,value_opp,border_value,← sub_eq_add_neg,sub_eq_zero] at h
    refine ⟨d,value A (q.1.1+1) y,?_⟩
    rw [h,add_sub_cancel_left,mul_div_assoc',lt_div_iff₀ H]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mass_le _ _ _) H.le)
    exact_mod_cast m
  · rintro ⟨d,y,h⟩
    obtain ⟨u,hu,_⟩ := written A y
    obtain ⟨v,hv,mv⟩ := written A ((d+1) • value A q.1.1 q.1.2 - lower G ℤ q.1.1 y)
    refine ⟨(d,u,v),?_,?_⟩
    · rw [← mv,mul_div_assoc',lt_div_iff₀ H] at h
      exact_mod_cast h
    · simp only [value_plus,value_copies,value_opp,border_value,hu,hv]
      abel

theorem necessity (A : Names G) :
    CE (fun a : Data => lower G ℤ a.1 (value A (a.1+1) a.2) = 0) ∧
    CE (fun a : Data => ∃ y, lower G ℤ a.1 y = value A a.1 a.2) ∧
    CE (fun q : Query => cost (real (value A q.1.1 q.1.2)) < (q.2.1:ℝ)/(q.2.2+1:ℝ)) ∧
    ∀ n : ℕ, Function.Surjective (value A n) := by
  refine ⟨test_cycles A,(test_boundaries A).of_iff ?_,(test_cut A).of_iff (accepts_iff A),?_⟩
  · intro a
    refine ⟨fun ⟨y,h⟩ => ⟨_,h⟩,?_⟩
    rintro ⟨y,h⟩
    obtain ⟨z,e,_⟩ := written A y
    exact ⟨z,by rw [e];exact h⟩
  · intro n x
    obtain ⟨z,e,_⟩ := written A x
    exact ⟨z,e⟩

end ZeroSeminorm.Words
