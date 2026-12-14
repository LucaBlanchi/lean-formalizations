module

public import AiMath.LittlewoodPrescriptionEntropy
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

/-- One parameter choice works uniformly for every reduction pair and every
sufficiently large degree. The entropy estimate concerns the complete
four-array prescription space. -/
structure UniformBranchParameters (σ : ℝ) where
  alpha : ℝ
  tau : ℝ
  eta : ℝ
  delta : ℝ
  epsilon : ℝ
  alpha_pos : 0<alpha
  tau_pos : 0<tau
  eta_pos : 0<eta
  delta_pos : 0<delta
  epsilon_pos : 0<epsilon
  alpha_scale : 16*alpha=σ
  tau_eq : tau=alpha
  eta_le_alpha : eta≤alpha/16
  delta_eq : delta=eta/9
  epsilon_le_alpha : epsilon≤alpha/64
  epsilon_le_tau : epsilon≤tau/8
  entropy : ∀ (N s : ℕ), 1≤N → (s:ℝ)≤eta*N →
    (Nat.card {w : WindowPrescription N // (windowExceptionSet w).card≤s}:ℝ) ≤
      Real.exp (epsilon*N)

theorem exists_uniform_branch_parameters (σ : ℝ) (hσ : 0<σ) :
    Nonempty (UniformBranchParameters σ) := by
  let α := σ/16
  let ε := α/128
  have hα : 0<α := by dsimp [α]; positivity
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨η₀,hη₀,hcount⟩ := windowPrescription_subexponential_density ε hε
  let η := min η₀ (α/16)
  have hη : 0<η := lt_min hη₀ (by positivity)
  refine ⟨{
    alpha := α
    tau := α
    eta := η
    delta := η/9
    epsilon := ε
    alpha_pos := hα
    tau_pos := hα
    eta_pos := hη
    delta_pos := div_pos hη (by norm_num)
    epsilon_pos := hε
    alpha_scale := by dsimp [α]; ring
    tau_eq := rfl
    eta_le_alpha := min_le_right _ _
    delta_eq := rfl
    epsilon_le_alpha := by dsimp [ε]; linarith
    epsilon_le_tau := by dsimp [ε]; linarith
    entropy := ?_
  }⟩
  intro N s hN hs
  apply hcount N s hN
  exact hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))

namespace UniformBranchParameters
variable {σ : ℝ} (p : UniformBranchParameters σ)

/-- A single degree threshold makes both scales large; it is independent of
all factors and all sampled lifts. -/
theorem eventually_large_scales : ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
    1≤N ∧ 16≤p.alpha*N ∧ 2≤p.eta*N := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (1:ℝ) (max (16/p.alpha) (2/p.eta)))
  refine ⟨N₀,?_⟩
  intro N hN
  have hNreal : (N₀:ℝ)≤N := by exact_mod_cast hN
  have hbig := hN₀.trans_le hNreal
  have h1 : (1:ℝ)<N := lt_of_le_of_lt (le_max_left _ _) hbig
  have hα : 16/p.alpha≤N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hbig.le
  have hη : 2/p.eta≤N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hbig.le
  refine ⟨by exact_mod_cast h1.le,?_,?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ p.alpha_pos).mp hα
  · simpa only [mul_comm] using (div_le_iff₀ p.eta_pos).mp hη

/-- The small-even threshold implies the exact integer exception budget
required by both finite branch estimates. -/
theorem small_even_budget (N E : ℕ) (hscale : 2≤p.eta*N)
    (hE : (E:ℝ)<p.delta*N) : 9*E≤4*⌊p.eta*N⌋₊ := by
  have hf := Nat.lt_floor_add_one (p.eta*(N:ℝ))
  rw [p.delta_eq] at hE
  have hreal : (9:ℝ)*(E:ℝ)≤4*(⌊p.eta*N⌋₊:ℝ) := by nlinarith
  exact_mod_cast hreal

/-- The actual half-factor reveal schedule still has a linear number of good
steps after subtracting the rounded exception allowance. -/
theorem dense_reveal_budget (N d : ℕ) (hscale : 16≤p.alpha*N)
    (hd : p.alpha*N≤d) :
    p.alpha*N/4 ≤ (((d-1)/2-⌊p.eta*N⌋₊:ℕ):ℝ) := by
  have hmNat : d≤2*((d-1)/2)+2 := by omega
  have hm : (d:ℝ)≤2*(((d-1)/2:ℕ):ℝ)+2 := by exact_mod_cast hmNat
  have hs := Nat.floor_le (show 0≤p.eta*(N:ℝ) from mul_nonneg p.eta_pos.le (Nat.cast_nonneg N))
  have hηN := mul_le_mul_of_nonneg_right p.eta_le_alpha (Nat.cast_nonneg N)
  have hsmReal : (⌊p.eta*N⌋₊:ℝ)≤(((d-1)/2:ℕ):ℝ) := by nlinarith
  have hsm : ⌊p.eta*N⌋₊≤(d-1)/2 := by exact_mod_cast hsmReal
  rw [Nat.cast_sub hsm]
  nlinarith

/-- The unexposed middle, active pairs and exceptional pairs fit in the
sparse support allowance, including every floor/ceiling error. -/
theorem sparse_support_budget (N d : ℕ) (hscale : 16≤p.alpha*N)
    (hd : (d:ℝ)<p.alpha*N) :
    d+1+2*(⌈p.tau*N⌉₊+⌊p.eta*N⌋₊)≤⌊σ*N⌋₊ := by
  have hr := Nat.ceil_lt_add_one (show 0≤p.tau*(N:ℝ) from mul_nonneg p.tau_pos.le (Nat.cast_nonneg N))
  have hs := Nat.floor_le (show 0≤p.eta*(N:ℝ) from mul_nonneg p.eta_pos.le (Nat.cast_nonneg N))
  have hℓ := Nat.lt_floor_add_one (σ*(N:ℝ))
  have hηN := mul_le_mul_of_nonneg_right p.eta_le_alpha (Nat.cast_nonneg N)
  rw [p.tau_eq] at hr
  have hσN : σ*(N:ℝ)=16*(p.alpha*N) := by
    have he := congrArg (fun x : ℝ => x*N) p.alpha_scale
    nlinarith
  have hreal : ((d+1+2*(⌈p.tau*N⌉₊+⌊p.eta*N⌋₊):ℕ):ℝ)≤(⌊σ*N⌋₊:ℝ) := by
    push_cast
    rw [p.tau_eq]
    nlinarith
  exact_mod_cast hreal

end UniformBranchParameters
#print axioms exists_uniform_branch_parameters
#print axioms UniformBranchParameters.sparse_support_budget
end AiMath.Littlewood
