module

public import Matrices.ExceptionalTowerSelect
public import Matrices.SieveHalfRadical
public import Matrices.ExceptionalTransfer

@[expose] public section

namespace Matrices
open Polynomial Finset Module NumberField

noncomputable def exceptionalTowerConstant (d m : ℕ) : ℝ :=
  (d^2*m+1 : ℕ)* (exceptionalThetaBox d m * exceptionalFibreBox d m)

theorem exceptional_tower_count {d m n : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hn' : d*m = n) {R : ℝ} (hr : 1 ≤ R) (S : Finset ℚ[X])
    (h : ∀ f ∈ S, f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧ ExceptionalTowerSelected d m R f) :
    (S.card:ℝ) ≤ exceptionalTowerConstant d m * R^(n*(n-1)/2) := by
  classical
  have hr' : 0 < R := by linarith
  have hh (f) (hf : f ∈ S) : ∃ c : ℕ, ∃ P : ℤ[X], c ≤ d^2*m ∧
      ExceptionalThetaWeight d m R P ∧ ExceptionalTowerLift d m c R (P.map (algebraMap ℤ ℚ)) f := by
    obtain ⟨c,hc,P,hP,hL⟩ := (h f hf).2.2.2
    exact ⟨c,P,hc,hP,hL⟩
  choose! c P hv using hh
  have hcard : ((S.image c).card:ℝ) ≤ ((d^2*m+1:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    rw [←card_range (d^2*m+1)]
    refine card_le_card ?_
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (hv f hf).1)
  have ht : 0 ≤ exceptionalThetaBox d m := by unfold exceptionalThetaBox exceptionalThetaConstant; positivity
  have hf : 0 ≤ exceptionalFibreBox d m := by unfold exceptionalFibreBox; positivity
  rw [exceptionalTowerConstant,mul_assoc]
  refine le_trans (exceptional_fibres S c ?_) (mul_le_mul_of_nonneg_right hcard (by positivity))
  intro z _
  let A := S.filter fun f => c f = z
  have hp := exceptional_theta_count (d := d) (m := m) hr (A.image P) (by
    intro Q hQ; obtain ⟨f,hf,rfl⟩ := mem_image.mp hQ; exact (hv f (mem_filter.mp hf).1).2.1)
  have hu := exceptional_fibres A P (fun Q _ => exceptional_tower_fibre (d := d) (n := n)
    (c := z) hm hr (q := Q.map (algebraMap ℤ ℚ)) _ (by
      intro f hf
      obtain ⟨hf,hq⟩ := mem_filter.mp hf
      obtain ⟨hf,hz⟩ := mem_filter.mp hf
      exact ⟨(h f hf).1,(h f hf).2.1,(h f hf).2.2.1,by rw [←hz,←hq];exact (hv f hf).2.2⟩))
  refine hu.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_)
  rw [mul_mul_mul_comm,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by
    subst n
    exact imprimitive_cost hd hm hn)) (by positivity)

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField

noncomputable def exceptionalImprimitiveConstant (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1) ×ˢ range (n+1), exceptionalTowerConstant p.1 p.2

theorem exceptionalTowerConstant_nonneg (d m : ℕ) : 0 ≤ exceptionalTowerConstant d m := by
  unfold exceptionalTowerConstant exceptionalThetaBox exceptionalThetaConstant exceptionalFibreBox
  positivity

theorem exceptionalImprimitiveConstant_nonneg (n : ℕ) : 0 ≤ exceptionalImprimitiveConstant n :=
  sum_nonneg fun _ _ => exceptionalTowerConstant_nonneg _ _

theorem exceptional_imprimitive_bound {n : ℕ} (hn : 5 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    (S : Finset ℚ[X]) (hs : S ⊆ exceptionalPolynomials n T)
    (hi : ∀ f ∈ S, ¬ExceptionalPrimitiveCase f) :
    (S.card:ℝ) ≤ exceptionalImprimitiveConstant n *
      (exceptionalRootRadius n * T)^(n*(n-1)/2) := by
  classical
  let R := exceptionalRootRadius n*T
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le (exceptionalRootRadius_one n) ht
  have hr' : 0 < R := by linarith
  have hh (f) (hf : f ∈ S) := exceptional_tower_select hn ht (hs hf) (hi f hf)
  choose! d m h using (fun f hf => (hh f hf).2.2.2)
  let u (f : ℚ[X]) := (d f,m f)
  let Z := range (n+1) ×ˢ range (n+1)
  have hu (f) (hf : f ∈ S) : u f ∈ Z := by
    obtain ⟨hd,hm,he,_⟩ := h f hf
    have hl := Nat.mul_le_mul_left (d f) (by omega : 1 ≤ m f)
    have hr := Nat.mul_le_mul_right (m f) (by omega : 1 ≤ d f)
    simp only [u,Z,mem_product,mem_range]
    omega
  have he := sum_fiberwise_of_maps_to (s := S) (t := Z) (g := u) hu (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he,exceptionalImprimitiveConstant,sum_mul]
  apply sum_le_sum
  rintro ⟨a,b⟩ _
  let A := S.filter fun f => u f = (a,b)
  rcases A.eq_empty_or_nonempty with h0|⟨f,hf⟩
  · have hc := exceptionalTowerConstant_nonneg a b
    change (A.card:ℝ) ≤ exceptionalTowerConstant a b * R^(n*(n-1)/2)
    rw [h0,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hfS,he⟩ := mem_filter.mp hf
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  subst a b
  obtain ⟨hd,hm,he,_⟩ := h f hfS
  refine exceptional_tower_count hn hd hm he hr _ ?_
  intro g hg
  obtain ⟨hg,hfg⟩ := mem_filter.mp hg
  obtain ⟨ha,hb⟩ := Prod.mk.inj hfg
  exact ⟨(hh g hg).1,(hh g hg).2.1,(hh g hg).2.2.1,by
    rw [←ha,←hb];exact (h g hg).2.2.2⟩

end Matrices

namespace Matrices
open Polynomial Finset Filter Real

/-- Weighted polynomial count in Theorem 8, including all primitive and imprimitive cases. -/
theorem exceptional_polynomial_bound {n : ℕ} (hn : 5 ≤ n) : ExceptionalPolynomialBound n := by
  classical
  intro ε he
  obtain ⟨B,hb,hp⟩ := exceptional_primitive_bound hn he
  have hc := exceptionalImprimitiveConstant_nonneg n
  have hL : 0 < exceptionalRootRadius n := zero_lt_one.trans_le (exceptionalRootRadius_one n)
  refine ⟨B + exceptionalImprimitiveConstant n * (exceptionalRootRadius n)^(n*(n-1)/2),
    by positivity,?_⟩
  intro T ht
  have ht1 : 1 ≤ T := by linarith
  let S := exceptionalPolynomials n T
  have hu := hp ht (S.filter ExceptionalPrimitiveCase)
    (filter_subset _ _) (fun _ hf => (mem_filter.mp hf).2)
  have hv := exceptional_imprimitive_bound hn ht1 (S.filter fun f => ¬ ExceptionalPrimitiveCase f)
    (filter_subset _ _) (fun _ hf => (mem_filter.mp hf).2)
  rw [mul_pow,←mul_assoc] at hv
  have he' : ((n*(n-1)/2:ℕ):ℝ) ≤ (n:ℝ)*(n-1)/2 + 1/2 + ε := by
    have hh : ((n*(n-1)/2:ℕ):ℝ)*2 ≤ ((n*(n-1):ℕ):ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n*(n-1)) 2
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh
    linarith
  have hh := Real.rpow_le_rpow_of_exponent_le ht1 he'
  rw [Real.rpow_natCast] at hh
  have hf := add_le_add hu (hv.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
  rw [←Nat.cast_add,card_filter_add_card_filter_not,←add_mul] at hf
  exact hf

/-- Theorem 8 in degrees at least five, with the separate prescribed-polynomial
theorem as its only external mathematical input. -/
theorem exceptional_matrix_bound {n : ℕ} (hn : 5 ≤ n) (b : Body)
    (hu : Prescribed.UniformBound n) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount n b T : ℝ) - reducibleCount n b T)
      =O[atTop] (fun T : ℝ => T^(((n^2-n+1:ℕ):ℝ)-1/2+ε)) :=
  exceptional_transfer hn b hu (exceptional_polynomial_bound hn) ε he

theorem exceptional_matrix_asymptotic {n : ℕ} (hn : 5 ≤ n) (b : Body)
    (hu : Prescribed.UniformBound n) :
    (fun T => (exceptionalCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1)) :=
  exceptional_asymptotic_transfer hn b hu (exceptional_polynomial_bound hn)

end Matrices
