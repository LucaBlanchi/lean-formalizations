module

public import Proofs.WordModel

@[expose] public section

namespace ZeroSeminorm.Words

open Digits
noncomputable section

def realMap {α : Type} : (α →₀ ℤ) →+ Chain α where
  toFun := real
  map_zero' := real_zero _
  map_add' := real_add

theorem real_copies {α : Type} (x : α →₀ ℤ) (d : ℕ) :
    real (d • x) = (d:ℝ) • real x := by
  rw [Nat.cast_smul_eq_nsmul]
  exact map_nsmul realMap d x

variable {G : Type} [Group G] {n : ℕ}

theorem border_real (y : Chains ℤ G (n+1)) :
    real (lower G ℤ n y) = Bar.bd G n (real y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add,real_add,real_add,map_add,hy,hz]
  | single a c =>
    have H (t : Fin (n+2) → G) :
        real (lower G ℤ n (simplex ℤ t)) = Bar.bd G n (real (simplex ℤ t)) := by
      rw [lower_simplex]
      change realMap (∑ i : Fin (n+2), (-1:ℤ)^i.val • simplex ℤ (t ∘ i.succAbove)) = _
      rw [map_sum,show real (simplex ℤ t) = Bar.gen t from real_single _,Bar.bd_gen]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one]
      exact congrArg (_ • ·) (real_single _)
    have h := H (Bar.unitTuple a)
    rw [simplex_unit] at h
    rw [show Finsupp.single a c = c • Finsupp.single a (1:ℤ) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul]
    change realMap _ = Bar.bd G n (realMap _)
    rw [map_zsmul,map_zsmul,map_zsmul]
    exact congrArg (c • ·) h

theorem mass_le (A : Names G) (n : ℕ) (x : Expr) :
    ‖real (value A n x)‖ ≤ (mass x : ℝ) := by
  have E (l : List Atom) : ‖real (expand A n l)‖ ≤ (l.length : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [expand_cons,real_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (_:ℝ) 1]
      apply (norm_add_le _ _).trans
      exact add_le_add (by rw [simplex,real_single,Chain.norm_basis]) ih
  rw [value,real_sub,mass,Nat.cast_add]
  exact (norm_sub_le _ _).trans (add_le_add (E _) (E _))

theorem norm_step {α : Type} (a : α) (c : ℤ) (f : α →₀ ℤ) (h : a ∉ f.support) :
    ‖real (Finsupp.single a c + f)‖ = |(c:ℝ)| + ‖real f‖ := by
  classical
  have N (x : α →₀ ℤ) (s : Finset α) (hs : x.support ⊆ s) :
      ‖real x‖ = ∑ i ∈ s, |(x i:ℝ)| := by
    change Finsupp.sum (real x) (fun _ z => ‖z‖) = _
    rw [Finsupp.sum_of_support_subset (real x)
      (show Finsupp.support (real x) ⊆ s from (Finsupp.support_mapRange).trans hs)
      (fun _ z => ‖z‖) (by simp)]
    simp [real,Real.norm_eq_abs]
  have ha : f a = 0 := by simpa using h
  rw [N (Finsupp.single a c + f) (insert a f.support) (by
    intro i hi
    by_cases H : i = a
    · simp [H]
    · apply Finset.mem_insert_of_mem
      rw [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_eq_of_ne H,zero_add] at hi
      exact Finsupp.mem_support_iff.mpr hi),
    Finset.sum_insert h,N f f.support (by rfl)]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,ha,add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≠ a := by rintro rfl; contradiction
  simp [Finsupp.single_eq_of_ne hi']

theorem written (A : Names G) (x : Chains ℤ G n) :
    ∃ z, value A n z = x ∧ (mass z : ℝ) = ‖real x‖ := by
  induction x using Finsupp.induction with
  | zero => exact ⟨([],[]),by simp,by simp [mass]⟩
  | single_add a c f hx _ ih =>
    obtain ⟨z,hz,mz⟩ := ih
    obtain ⟨t,ht⟩ := coords_onto A n a
    have H (k : ℕ) : ∃ w, value A n w = Finsupp.single a (k:ℤ) ∧ mass w = k := by
      refine ⟨copies k ([t],[]),?_,by rw [mass_copies];simp [mass]⟩
      unfold coords at ht
      rw [value_copies,value]
      simp only [expand_cons,expand_nil,sub_zero,add_zero,simplex,ht,
        Finsupp.smul_single,Nat.smul_one_eq_cast]
    have K : ∃ w, value A n w = Finsupp.single a c ∧ (mass w : ℝ) = |(c:ℝ)| := by
      by_cases h : 0 ≤ c
      · obtain ⟨w,hw,mw⟩ := H c.toNat
        exact ⟨w,by simpa [Int.toNat_of_nonneg h] using hw,
          by rw [mw,abs_of_nonneg (by exact_mod_cast h),← Int.cast_natCast,Int.toNat_of_nonneg h]⟩
      · have hc : 0 ≤ -c := by omega
        obtain ⟨w,hw,mw⟩ := H (-c).toNat
        refine ⟨opp w,?_,?_⟩
        · rw [value_opp,hw,Int.toNat_of_nonneg hc,Finsupp.single_neg,neg_neg]
        rw [mass_opp,mw,← Int.cast_natCast,Int.toNat_of_nonneg hc,Int.cast_neg,
          abs_of_neg (by exact_mod_cast (lt_of_not_ge h))]
    obtain ⟨w,hw,mw⟩ := K
    exact ⟨plus w z,by rw [value_plus,hw,hz],by rw [mass_plus,Nat.cast_add,mw,mz,norm_step a c f hx]⟩

end
end ZeroSeminorm.Words
