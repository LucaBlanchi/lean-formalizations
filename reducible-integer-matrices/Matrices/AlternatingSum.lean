module

public import Matrices.AlternatingPowers
public import Matrices.AlternatingDecay

@[expose] public section

namespace Matrices
open Finset Module
noncomputable section

def altProfile (r : ℕ) (A : IntSquare 6) : Fin r → ℕ :=
  if h : finrank ℚ (alternatingSupport A) = r then (altPlace A h).shell else 0

def altRankConst (r p : ℕ) : ℝ :=
  (alternatingShellConst 6 r : ℝ) * (1 + alternatingLoss 6 r ^ 2)^p * 2^r

theorem altRankConst_nonneg (r p : ℕ) : 0 ≤ altRankConst r p := by
  unfold altRankConst
  positivity

theorem alternating_rank_size {r : ℕ} (p : ℕ) {T : ℝ} (ht : 1 ≤ T)
    (s : Finset (IntSquare 6)) (ha : ∀ A ∈ s, AlternatingMatrix A ∧ IntEntryBound T A)
    (hr : ∀ A ∈ s, finrank ℚ (alternatingSupport A) = r)
    (D : (Fin r → ℕ) → Fin r → ℕ)
    (hi : ∀ {m m'}, Monotone m → AltAdmissible (altBudget 6 r T) m →
      Monotone m' → AltAdmissible (altBudget 6 r T) m' → D m = D m' → m = m')
    (hd : ∀ {m}, Monotone m → AltAdmissible (altBudget 6 r T) m →
      6 * (∑ i, m i) + altCoeffPower (altBudget 6 r T) m + (∑ i, D m i) ≤
        p * altBudget 6 r T + altShearPower m) :
    (s.card : ℝ) ≤ altRankConst r p * T^p := by
  let t := altBudget 6 r T
  let u := s.image (altProfile r)
  have he (A) (h : A ∈ s) : altProfile r A = (altPlace A (hr A h)).shell := by
    rw [altProfile,dite_eq_left (hr A h)]
  have hu (m) (h : m ∈ u) : Monotone m ∧ AltAdmissible t m := by
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
    rw [he A hA]
    exact ⟨AltSpace.shell_mono _,(altPlace_factor (ha A hA).1 (hr A hA)
      (zero_le_one.trans ht) (ha A hA).2).1⟩
  have hj : Set.InjOn D (u : Set (Fin r → ℕ)) :=
    fun m h m' h' => hi (hu m h).1 (hu m h).2 (hu m' h').1 (hu m' h').2
  have hh : ∑ m ∈ u, (1/2:ℝ)^(∑ i, D m i) ≤ 2^r := by
    have hu' := altGeometric_sum (u.image D)
    rwa [Finset.sum_image hj] at hu'
  have ht' : (2:ℝ)^t ≤ (1 + alternatingLoss 6 r ^ 2)*T := by
    have hl := alternatingShell_mono (show alternatingLoss 6 r ^ 2*T ≤
      (1 + alternatingLoss 6 r ^ 2)*T by linarith)
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans (alternatingShell_le ?_)
    exact one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (alternatingLoss 6 r)]) ht
  calc
    _ = ∑ m ∈ u, ((s.filter (fun A => altProfile r A = m)).card : ℝ) := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := u)
        (g := altProfile r) (fun _ h => Finset.mem_image_of_mem _ h) (fun _ => (1:ℝ))).symm
    _ ≤ ∑ m ∈ u, alternatingShellConst 6 r * 2^(p*t) * (1/2:ℝ)^(∑ i, D m i) := by
      apply Finset.sum_le_sum
      intro m h
      exact altDecay_fixed (zero_le_one.trans ht) _
        (fun A hA => ha A (mem_filter.mp hA).1) (fun A hA => hr A (mem_filter.mp hA).1)
        m (hu m h).1 (fun A hA => (he A (mem_filter.mp hA).1).symm.trans (mem_filter.mp hA).2)
        (D m) p (hd (hu m h).1 (hu m h).2)
    _ ≤ alternatingShellConst 6 r * ((1 + alternatingLoss 6 r ^ 2)*T)^p * (2:ℝ)^r := by
      rw [← Finset.mul_sum,Nat.mul_comm p t,pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' p)
        (by positivity)) hh (sum_nonneg (by intros; positivity)) (by positivity)
    _ = _ := by unfold altRankConst; rw [mul_pow]; ring

end
end Matrices
