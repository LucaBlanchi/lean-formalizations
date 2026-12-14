module

public import AiMath.LittlewoodSignProbability
public import OdlyzkoPoonen.Asymptotics.CyclotomicTruncation

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Topology Classical

/-- All positive cyclotomic orders of a sign polynomial lie in this finite
set; no modular randomness is used. -/
theorem sign_cyclotomic_order_le {N k : ℕ} (v : Fin N → Bool)
    (hd : cyclotomic k ℤ ∣ signPolynomial v) : k≤2*N^2 := by
  have hdegree := natDegree_le_of_dvd hd (signPolynomial_monic v).ne_zero
  rw [natDegree_cyclotomic,signPolynomial_natDegree] at hdegree
  exact (order_le_two_totient_sq k).trans (by gcongr)

/-- A coarse but uniform high-degree tail sufficient for arbitrary
polynomial accuracy after a logarithmic cutoff. -/
theorem signProbability_high_cyclotomic_le {n : ℕ} (_hn : 1≤n) (L : ℕ) :
    signProbability n (fun p => ∃ k,0<k ∧ L≤k.totient ∧ cyclotomic k ℤ ∣ p)≤
      4*(n:ℝ)^2/(2:ℝ)^L := by
  let s := (Finset.Icc 1 (2*n^2)).filter (fun k => L≤k.totient)
  have hc : s.card≤2*n^2 := by
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  calc
    _ ≤ uniformProbability (fun w : Fin n → Bool => ∃ k∈s,cyclotomic k ℤ ∣ signPolynomial w) := by
      apply uniformProbability_mono
      rintro w ⟨k,hk,hL,hd⟩
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,sign_cyclotomic_order_le w hd⟩,hL⟩,hd⟩
    _ ≤ (s.card:ℝ)*(2/(2:ℝ)^L) := by
      apply uniformProbability_exists_mem_le_card_mul
      intro k hk
      have hL := (Finset.mem_filter.mp hk).2
      calc
        _ ≤ 1/(2:ℝ)^k.totient := by
          simpa only [signProbability,natDegree_cyclotomic] using signProbability_fixed_divisor_bound n (cyclotomic k ℤ)
        _ ≤ 2/(2:ℝ)^L := by
          apply (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_right₀ (by norm_num) hL)).trans
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (2*(n:ℝ)^2)*(2/(2:ℝ)^L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hc
    _ = _ := by ring

lemma signProbability_cyclotomic_degree_range_fixed_le {n k L D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hk : D ≤ k.totient) (hkL : k.totient < L)
    (hsmall : 8 * (L : ℝ) / Real.sqrt (n : ℝ) ≤ 1) :
    signProbability n (fun p ↦ cyclotomic k ℤ ∣ p) ≤
      (8 * (L : ℝ) / Real.sqrt (n : ℝ)) ^ D := by
  have hk0 : 0 < k := Nat.totient_pos.mp (by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have horder : k ≤ 2 * L ^ 2 := by
    calc
      _ ≤ 2 * k.totient ^ 2 := order_le_two_totient_sq k
      _ ≤ _ := by gcongr
  have hbase : 4 / Real.sqrt ((n : ℝ) / k) ≤ 8 * (L : ℝ) / Real.sqrt (n : ℝ) :=
    residue_atom_scale_le_cutoff hnR hkR (Nat.cast_nonneg L) (by exact_mod_cast horder)
  calc
    _ ≤ (4 / Real.sqrt ((n : ℝ) / k)) ^ k.totient :=
      signProbability_cyclotomic_residue_bound hn hk0
    _ ≤ (8 * (L : ℝ) / Real.sqrt (n : ℝ)) ^ k.totient := by gcongr
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) hsmall hk

/-- Uniform finite bound for all cyclotomic degrees in `[D,L)`. -/
theorem signProbability_cyclotomic_degree_range_le {n L D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hsmall : 8 * (L : ℝ) / Real.sqrt (n : ℝ) ≤ 1) :
    signProbability n
      (fun p ↦ ∃ k, D ≤ k.totient ∧ k.totient < L ∧ cyclotomic k ℤ ∣ p) ≤
      2 * (L : ℝ) ^ 2 * (8 * (L : ℝ) / Real.sqrt (n : ℝ)) ^ D := by
  let s := (Finset.Icc 1 (2 * L ^ 2)).filter
    (fun k : ℕ ↦ D ≤ k.totient ∧ k.totient < L)
  have hc : s.card ≤ 2 * L ^ 2 := by
    calc
      _ ≤ (Finset.Icc 1 (2 * L ^ 2)).card := Finset.card_filter_le _ _
      _ = _ := by simp
  calc
    _ ≤ uniformProbability (fun w : Fin n → Bool ↦
        ∃ k ∈ s, cyclotomic k ℤ ∣ signPolynomial w) := by
      apply uniformProbability_mono
      rintro w ⟨k, hk, hkL, hd⟩
      have hk0 : 0 < k := Nat.totient_pos.mp (by omega)
      have ho : k ≤ 2 * L ^ 2 := by
        calc
          _ ≤ 2 * k.totient ^ 2 := order_le_two_totient_sq k
          _ ≤ _ := by gcongr
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, ho⟩, hk, hkL⟩, hd⟩
    _ ≤ (s.card : ℝ) * (8 * (L : ℝ) / Real.sqrt (n : ℝ)) ^ D := by
      apply uniformProbability_exists_mem_le_card_mul
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      exact signProbability_cyclotomic_degree_range_fixed_le hn hD h.1 h.2 hsmall
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hc

/-- A cutoff bound covering every order whose cyclotomic degree is at least `D`. -/
theorem signProbability_cyclotomic_degree_at_least_le {n L D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hsmall : 8 * (L : ℝ) / Real.sqrt (n : ℝ) ≤ 1) :
    signProbability n
      (fun p ↦ ∃ k, D ≤ k.totient ∧ cyclotomic k ℤ ∣ p) ≤
      2 * (L : ℝ) ^ 2 * (8 * (L : ℝ) / Real.sqrt (n : ℝ)) ^ D +
        4 * (n : ℝ) ^ 2 / (2 : ℝ) ^ L := by
  let E := fun p : ℤ[X] ↦ ∃ k, D ≤ k.totient ∧ k.totient < L ∧ cyclotomic k ℤ ∣ p
  let F := fun p : ℤ[X] ↦ ∃ k, 0 < k ∧ L ≤ k.totient ∧ cyclotomic k ℤ ∣ p
  calc
    _ ≤ signProbability n (fun p ↦ E p ∨ F p) := by
      apply uniformProbability_mono
      rintro w ⟨k, hk, hd⟩
      by_cases hL : k.totient < L
      · exact Or.inl ⟨k, hk, hL, hd⟩
      · exact Or.inr ⟨k, Nat.totient_pos.mp (by omega), by omega, hd⟩
    _ ≤ signProbability n E + signProbability n F :=
      signProbability_or_le_add _ E F
    _ ≤ _ := add_le_add (signProbability_cyclotomic_degree_range_le hn hD hsmall)
      (signProbability_high_cyclotomic_le hn L)


theorem signProbability_cyclotomic_degree_tail_isBigO (R : ℕ) :
    (fun n : ℕ ↦ signProbability n
      (fun p ↦ ∃ k, 2 * R + 1 ≤ k.totient ∧ cyclotomic k ℤ ∣ p)) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ R)⁻¹) := by
  refine isBigO_iff.mpr ⟨2 * (8 : ℝ) ^ (2 * R + 1) + 4, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_scaledCyclotomicCutoff_pow_le_sqrt (R + 1) (2 * R + 3),
    eventually_scaledCyclotomicCutoff_scale_le_one (R + 1)] with n hn hL hsmall
  have h := signProbability_cyclotomic_degree_at_least_le hn
    (show 1 ≤ 2 * R + 1 by omega) hsmall
  have hm := cyclotomic_middle_scaled_bound (R := R) hn hL
  have hh := cyclotomic_high_scaled_bound (R := R) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hprod := mul_le_mul_of_nonneg_right h (pow_nonneg hn0.le R)
  have hp0 : 0 ≤ signProbability n
      (fun p ↦ ∃ k, 2 * R + 1 ≤ k.totient ∧ cyclotomic k ℤ ∣ p) :=
    uniformProbability_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hp0,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn0.le R))]
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hn0 R)]
  nlinarith


#print axioms signProbability_cyclotomic_degree_tail_isBigO
end AiMath.Littlewood
