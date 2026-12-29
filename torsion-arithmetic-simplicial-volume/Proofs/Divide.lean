module

public import Proofs.Correct
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Matrix
namespace BoundaryMinors
variable {F I : Type*} [Fintype I] {p : ℕ}

theorem bezout (hp : p.Prime) (d : ℤ) (e : ¬ (p:ℤ) ∣ d) :
    ∃ a b : ℤ, (p:ℤ)*a + d*b = 1 := by
  have g : Int.gcd p d = 1 := by
    change Nat.gcd (Int.natAbs ↑p) d.natAbs = 1
    rw [Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr e)
  exact ⟨_,_,(Int.gcd_eq_gcd_ab p d).symm.trans (by simp [g])⟩

theorem clear (hp : p.Prime) (B : Matrix I F ℤ) (x z : I → ℤ)
    (k : ℕ) (d : ℤ) (nd : ¬ (p:ℤ)^k ∣ d)
    (h : (d • x - ((p:ℤ)^k) • z) ᵥ* B = 0) :
    ∃ y : I → ℤ, y ᵥ* B = 0 ∧ ∀ i, (p:ℤ) ∣ y i - x i := by
  induction k generalizing d with
  | zero => exact (nd (by simp)).elim
  | succ k ih =>
    rw [pow_succ'] at h nd
    by_cases v : (p:ℤ) ∣ d
    · obtain ⟨q,rfl⟩ := v
      have n : ¬ (p:ℤ)^k ∣ q := fun c => nd (mul_dvd_mul_left _ c)
      rw [mul_smul,mul_smul,← smul_sub,smul_vecMul] at h
      exact ih q n ((smul_eq_zero.mp h).resolve_left (by exact_mod_cast hp.ne_zero))
    obtain ⟨a,b,e⟩ := bezout hp d v
    refine ⟨b • (d • x - ((p:ℤ)*p^k) • z),by rw [smul_vecMul,h,smul_zero],fun i => ?_⟩
    refine ⟨-a*x i-b*p^k*z i,?_⟩
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linear_combination x i * e

end BoundaryMinors
