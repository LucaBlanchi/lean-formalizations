module

public import Matrices.ExceptionalCounts
public import Matrices.PrescribedModel
public import Matrices.LineMain

@[expose] public section

namespace Matrices

open Polynomial Finset Filter Real

/-- Weighted-box input to the transfer from irreducible polynomials to matrices. -/
def ExceptionalPolynomialBound (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
    ((exceptionalPolynomials n T).card : ℝ) ≤ C * T^((n:ℝ)*(n-1)/2+1/2+ε)

theorem charpolyMultiplicity_le_box (n : ℕ) (b : Body) (T : ℝ) (f : ℚ[X]) :
    charpolyMultiplicity n b T f ≤ Prescribed.count n f T := by
  apply card_le_card
  intro A hA
  obtain ⟨⟨he,_⟩,hf⟩ := mem_family.mp hA
  exact mem_family.mpr ⟨⟨he,by simp⟩,hf⟩

/-- Transfer in the two regions. The two independent inputs each use half of ε. -/
theorem exceptional_transfer {n : ℕ} (hn : 5 ≤ n) (b : Body)
    (hu : Prescribed.UniformBound n) (hp : ExceptionalPolynomialBound n)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount n b T : ℝ) - reducibleCount n b T)
      =O[atTop] (fun T : ℝ => T^(((n^2-n+1:ℕ):ℝ)-1/2+ε)) := by
  classical
  obtain ⟨U,hU,h1⟩ := hu (ε/2) (by linarith)
  obtain ⟨P,hP,h2⟩ := hp (ε/2) (by linarith)
  refine Asymptotics.isBigO_iff.mpr ⟨P*U,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have ht0 : 0 < T := by linarith
  have h3 (f : ℚ[X]) (hf : f ∈ exceptionalPolynomials n T) :
      (charpolyMultiplicity n b T f : ℝ) ≤ U * T^((n:ℝ)*(n-1)/2+ε/2) := by
    refine le_trans (Nat.cast_le.mpr (charpolyMultiplicity_le_box n b T f)) ?_
    obtain ⟨g,hg,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
    have hg' := (Set.Finite.mem_toFinset _).mp hg
    exact h1 g hg'.1 hg'.2.1 ht
  have hle : reducibleCount n b T ≤ exceptionalCount n b T := by
    rw [exceptional_decomposition (by omega : 0 < n)]
    omega
  rw [← Nat.cast_sub hle, exceptional_count_exact (by omega : 0 < n) b ht0.le,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Nat.cast_sum]
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h2 ht) (by positivity)).trans_eq ?_
  have hsq : n ≤ n^2 := by nlinarith
  rw [mul_mul_mul_comm, ← Real.rpow_add ht0, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow,
    Nat.cast_one]
  congr 2
  ring

theorem exceptional_asymptotic_transfer {n : ℕ} (hn : 5 ≤ n) (b : Body)
    (hu : Prescribed.UniformBound n) (hp : ExceptionalPolynomialBound n) :
    (fun T => (exceptionalCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1)) := by
  have hh := exceptional_transfer hn b hu hp (1/2) (by norm_num)
  simp only [sub_add_cancel,Real.rpow_natCast] at hh
  have h := hh.add (reducibleCount_asymptotic (by omega : 3 ≤ n) b)
  simpa only [Pi.add_def, sub_add_sub_cancel] using h

end Matrices
