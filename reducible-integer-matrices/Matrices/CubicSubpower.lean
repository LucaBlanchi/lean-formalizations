module

public import Matrices.CubicNormCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Matrices.BinaryNorm
open Finset
noncomputable section

theorem norm_count_subpower (a : ℤ) (ha : 1 ≤ a) (d : ℕ) {B ε : ℝ} (hb : 0 ≤ B)
    (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {N : ℕ}, 0 < N →
      (N:ℝ) ≤ B*T^d → ∀ s : Finset (ℤ × ℤ), (∀ u ∈ s, norm a u = N) →
      (s.card : ℝ) ≤ C*T^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((d:ℝ)/ε)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ)<k from lt_of_le_of_lt (by positivity) hk)
  obtain ⟨D,hD⟩ := divisorBound (2*k) (by omega)
  let M := (D:ℝ)*B + 1
  have hm : 1 ≤ M := by unfold M;linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hb]
  refine ⟨M*(classSize a+1),by positivity,?_⟩
  intro T ht N hn hu s hs
  have hh : (N.divisors.card : ℝ)^2 ≤ M*T^ε := by
    apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
    rw [← pow_mul,mul_pow,← Real.rpow_mul_natCast (by positivity)]
    calc
      _ ≤ D*(N:ℝ) := by exact_mod_cast hD N hn
      _ ≤ D*(B*T^d) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← Real.rpow_natCast]
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact (show (D:ℝ)*B ≤ M by unfold M;linarith).trans (le_self_pow₀ hm hk'.ne')
        · exact Real.rpow_le_rpow_of_exponent_le ht (by rw [mul_comm];exact ((div_lt_iff₀ he).mp hk).le)
  have hd := Nat.cast_le (α := ℝ) |>.mpr (norm_count ha hn s hs)
  rw [Nat.cast_mul,Nat.cast_pow] at hd
  exact hd.trans ((mul_le_mul hh (le_add_of_nonneg_right zero_le_one) (by positivity)
    (by positivity)).trans_eq (by ring))

theorem norm_equation_bound (a : ℤ) (ha : 1 ≤ a) (d : ℕ) {B ε : ℝ} (hb : 0 ≤ B)
    (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {N : ℤ},
      (N:ℝ) ≤ B*T^d → ∀ s : Finset (ℤ × ℤ), (∀ u ∈ s, norm a u = N) →
      (s.card : ℝ) ≤ C*T^ε := by
  obtain ⟨C,hC,h⟩ := norm_count_subpower a ha d hb he
  refine ⟨C+1,by positivity,?_⟩
  intro T ht N hN s hs
  by_cases hn : 0 < N
  · have hh : (N.toNat:ℤ) = N := Int.toNat_of_nonneg hn.le
    have hu : (N.toNat:ℝ) ≤ B*T^d := by rw [← Int.cast_natCast,hh];exact hN
    exact (h ht (show 0 < N.toNat by omega) hu s (by rw [hh];exact hs)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hu : s ⊆ {(0,0)} := by
      intro u h
      have hh := hs u h
      unfold norm at hh
      have hl := mul_le_mul_of_nonneg_right ha (sq_nonneg u.2)
      exact mem_singleton.mpr (Prod.ext (by change u.1 = 0;nlinarith) (by change u.2 = 0;nlinarith))
    have hc : s.card ≤ 1 := (card_le_card hu).trans_eq (card_singleton _)
    exact (show (s.card:ℝ) ≤ 1 by exact_mod_cast hc).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow ht he.le))

end
end Matrices.BinaryNorm
