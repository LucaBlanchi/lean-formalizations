module

public import Matrices.PrescribedProfile
public import Matrices.PrescribedFactors
public import Matrices.PrescribedSubpower
public import Matrices.PrescribedIndexBound

@[expose] public section

namespace Matrices.Prescribed

open Finset Polynomial

/-- Summing the type bound loses an arbitrarily small power of T, uniformly
over all monic integral polynomials. Empty boxes require no root estimates. -/
theorem TypeBound.uniform {n : ℕ} (h : TypeBound n) : UniformBound n := by
  obtain ⟨C,b,hC,h⟩ := h
  intro ε he
  obtain ⟨D,hD,hsub⟩ := subpower b n he
  refine ⟨(((n+1)^(n*n) : ℕ):ℝ)*(C*D),by positivity,?_⟩
  intro f hf hd T ht
  have ht' : 1 ≤ T := by linarith
  obtain ⟨r,F,hF⟩ := factors_exist f hf hd
  let z : ℝ := n*(n-1 : ℝ)/2
  have htype (w : Columns n r) : (typeCount F w T:ℝ) ≤ C*D*T^(z+ε) := by
    rcases (family .box T (fun A : Mat n => A.charpoly = F.poly ∧ F.profile A = w)).eq_empty_or_nonempty
      with hz|⟨A,hA⟩
    · rw [typeCount,hz,card_empty,Nat.cast_zero]; positivity
    obtain ⟨ha,hp,rfl⟩ := mem_family.mp hA
    have hu (i : Fin r) :
        0 < orderIndex (F.p i) ∧ (orderIndex (F.p i):ℝ) ≤ ((2*n+1:ℝ)*T)^(2*n*n) := by
      let : Fact (Irreducible (F.p i)) := ⟨F.irred i⟩
      obtain ⟨g,_,hg⟩ := F.remove i
      exact ⟨orderIndex_pos (F.monic i) (F.integral i),index_bound (F.monic i)
        (F.integral i) ha (by rw [hp,hg];exact dvd_mul_of_dvd_left (dvd_pow_self _ (F.pos i).ne') _) ht'⟩
    have hl := hsub ht F.size_bounds.1 (fun i => orderIndex (F.p i))
      (fun i => (hu i).1) (fun i => (hu i).2)
    have hx : T^(exponent F (F.profile A)) ≤ T^z := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le ht'
      have hs := F.exponent_le hp
      have hh : 2 * exponent F (F.profile A) + n ≤ n*n := by
        rw [Nat.mul_sub,Nat.mul_one] at hs
        have := Nat.le_mul_self n
        omega
      have ht₀ : 2 * (exponent F (F.profile A):ℝ) + n ≤ (n:ℝ)*n := by exact_mod_cast hh
      unfold z
      nlinarith
    refine (h F (F.profile A) ht).trans ?_
    rw [mul_assoc (C * T ^ exponent F (F.profile A)),Real.rpow_add (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx hC.le) hl
      (mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2*T)) _)
        (prod_nonneg fun _ _ => by positivity)) (by positivity)).trans_eq (by ring)
  rw [← hF,count_eq_sum,Nat.cast_sum]
  refine (sum_le_sum (fun w _ => htype w)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc (((n+1)^(n*n):ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast profiles_card F.size_bounds.1) (by positivity)

end Matrices.Prescribed
