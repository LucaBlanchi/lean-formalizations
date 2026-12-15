module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace Matrices

open Finset MvPolynomial

variable {ι R : Type*} [Fintype ι] [CommRing R]

lemma exceptional_newton (a : ι → R) {t : R} {n : ℕ} (_hn : 0 < n)
    (h : ∀ i, 1 ≤ i → i ≤ n → t ∣ ∑ j, a j ^ i) :
    t ∣ (n:R) * (univ.val.map a).esymm n := by
  classical
  have he := congrArg (aeval a) (mul_esymm_eq_sum ι R n)
  simp only [map_mul, map_natCast, aeval_esymm_eq_multiset_esymm, map_sum,
    psum, map_pow, aeval_X] at he
  rw [he]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun b hb => ?_) _
  obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
  have hh := mem_antidiagonal.mp hb1
  exact dvd_mul_of_dvd_right (h b.2 (by omega) (by omega)) _

/-- Newton's identities with denominators cleared, over any characteristic-zero
domain. Only the first N power sums are needed. -/
theorem exceptional_power_dvd [IsDomain R] [CharZero R] (a : ι → R) {t : R}
    (h : ∀ i, 1 ≤ i → i ≤ Fintype.card ι →
      t * (Nat.factorial (Fintype.card ι):R) ∣ ∑ j, a j ^ i) (j : ι) :
    t ∣ a j ^ Fintype.card ι := by
  classical
  let s := univ.val.map a
  let N := Fintype.card ι
  have hs : s.card = N := by simp [s,N]
  have hd {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ N) : t ∣ s.esymm i := by
    have hh := exceptional_newton a hi (fun k hk hk' => h k hk (hk'.trans hi'))
    have hf : (i:R) ∣ (Nat.factorial N:R) := by
      exact map_dvd (Nat.castRingHom R) (Nat.dvd_factorial hi hi')
    have hne : (i:R) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hi
    apply (mul_dvd_mul_iff_left hne).mp
    rw [mul_comm (i:R) t]
    exact (mul_dvd_mul_left t hf).trans hh
  have hz : (s.map (fun x => Polynomial.X - Polynomial.C x)).prod.eval (a j) = 0 := by
    rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (a j),
      Multiset.mem_map.mpr ⟨a j, Multiset.mem_map.mpr ⟨j,by simp,rfl⟩,rfl⟩, by simp⟩
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, hs, sum_range_succ', Polynomial.eval_add] at hz
  simp only [pow_zero, Multiset.esymm_zero, map_one, one_mul, Nat.sub_zero,
    Polynomial.eval_pow, Polynomial.eval_X] at hz
  rw [← neg_eq_iff_add_eq_zero] at hz
  rw [← hz, dvd_neg]
  rw [Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (hd (Nat.succ_pos _) (mem_range.mp hi)) _) _

end Matrices
