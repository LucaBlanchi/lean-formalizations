module

public import Matrices.QuarticInvariants
public import Matrices.QuarticVieta

@[expose] public section

namespace Matrices.Quartic
open Polynomial Finset
noncomputable section

theorem divisor_count_subpower (d : ℕ) {B ε : ℝ} (hb : 0 ≤ B)
    (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {N : ℕ}, 0 < N →
      (N:ℝ) ≤ B*T^d → (N.divisors.card:ℝ) ≤ C*T^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((d:ℝ)/ε)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ)<k from lt_of_le_of_lt (by positivity) hk)
  obtain ⟨D,hD⟩ := divisorBound k hk'
  let M := (D:ℝ)*B + 1
  have hm : 1 ≤ M := by unfold M;linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hb]
  refine ⟨M,by positivity,?_⟩
  intro T ht N hn hu
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ D*(N:ℝ) := by exact_mod_cast hD N hn
    _ ≤ D*(B*T^d) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← Real.rpow_natCast]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact (show (D:ℝ)*B ≤ M by unfold M;linarith).trans (le_self_pow₀ hm hk'.ne')
      · exact Real.rpow_le_rpow_of_exponent_le ht (by rw [mul_comm];exact ((div_lt_iff₀ he).mp hk).le)

theorem pairing_fiber {b c : ℤ} (hc : c ≠ 0) (s : Finset ℤ)
    (hs : ∀ d ∈ s, ∃ y : ℤ, (b-y)*(4*d-y^2) = c^2) :
    s.card ≤ (c^2 : ℤ).natAbs.divisors.card * 2 := by
  choose y hy using fun d : s => hs d.val d.property
  have hm (d : s) : (b-y d).natAbs ∈ (c^2 : ℤ).natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨_,(hy d).symm⟩,
      Int.natAbs_ne_zero.mpr (pow_ne_zero _ hc)⟩
  let code : s → ↥((c^2 : ℤ).natAbs.divisors) × Bool :=
    fun d => (⟨_,hm d⟩,decide (0 ≤ b-y d))
  have hi : Function.Injective code := by
    intro d e hde
    have hh : (b-y d).natAbs = (b-y e).natAbs := congrArg Subtype.val (congrArg Prod.fst hde)
    have hsign : 0 ≤ b-y d ↔ 0 ≤ b-y e := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd hde
    have he : y d = y e := by omega
    have hu := hy d
    rw [he] at hu
    have hn : b-y e ≠ 0 := left_ne_zero_of_mul (by rw [hu];exact pow_ne_zero _ hc)
    have h := mul_left_cancel₀ hn (hu.trans (hy e).symm)
    exact Subtype.ext (by linarith)
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using
    Fintype.card_le_of_injective code hi

theorem coefficient_bounds {A : IntSquare 4} {T : ℝ} (ht : 0 ≤ T)
    (hb : IntEntryBound T A) :
    |(quarticB A : ℝ)| ≤ 16777216*T^2 ∧ |(quarticC A : ℝ)| ≤ 16777216*T^3 ∧
      |(quarticD A : ℝ)| ≤ 16777216*T^4 := by
  obtain ⟨h₁,h₂⟩ := centeredEven_coeff_bound ht hb
  refine ⟨h₁,?_,h₂⟩
  have hh := factor_coefficient_bound (A := quarticCenter A) (by positivity)
    (quarticCenter_bound hb) (quarticCenter A).charpoly_monic (dvd_refl _) 1
  norm_num [mul_pow] at hh
  unfold quarticC
  linarith [pow_nonneg ht 3]

end
end Matrices.Quartic
