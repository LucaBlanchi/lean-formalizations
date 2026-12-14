module

public import AiMath.LittlewoodCyclotomicTruncation

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Topology Classical

/-- The inverse square-root power is the half-integer real power used in
(4.1). Stated only at positive degrees, where no zero-base convention enters. -/
theorem inv_sqrt_pow_eq_rpow (N r : ℕ) (hN : 0<N) :
    1/(Real.sqrt (N:ℝ))^r=(N:ℝ)^(-(r:ℝ)/2) := by
  have hn : (0:ℝ)≤N := Nat.cast_nonneg N
  have he : (Real.sqrt (N:ℝ))^r=(N:ℝ)^((r:ℝ)/2) := by
    calc
      _ = ((N:ℝ)^(1/2:ℝ))^(r:ℝ) := by rw [Real.rpow_natCast,Real.sqrt_eq_rpow]
      _ = (N:ℝ)^((1/2:ℝ)*(r:ℝ)) := (Real.rpow_mul hn _ _).symm
      _ = _ := by congr 1; ring
  rw [he]
  rw [show -(r:ℝ)/2= -((r:ℝ)/2) by ring,Real.rpow_neg hn,one_div]

/-- Full cyclotomic truncation (4.1), at the claimed half-integer exponent.
The finite low-degree range is kept separate from the logarithmic cutoff,
so no logarithmic loss remains at the threshold degree r. -/
theorem signProbability_cyclotomic_degree_tail_half_isBigO (r : ℕ) (hr : 1≤r) :
    (fun N : ℕ => signProbability N (fun p => ∃ k,r≤k.totient ∧ cyclotomic k ℤ ∣ p)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^(-(r:ℝ)/2)) := by
  let L := 2*(r+1)+1
  let E := fun p : ℤ[X] => ∃ k,r≤k.totient ∧ k.totient<L ∧ cyclotomic k ℤ ∣ p
  let F := fun p : ℤ[X] => ∃ k,L≤k.totient ∧ cyclotomic k ℤ ∣ p
  let g := fun N : ℕ => 1/(Real.sqrt (N:ℝ))^r
  have hsmall : ∀ᶠ N : ℕ in atTop, 8*(L:ℝ)/Real.sqrt (N:ℝ)≤1 :=
    (show Tendsto (fun N : ℕ => 8*(L:ℝ)/Real.sqrt (N:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_le_const (by norm_num)
  have hlow : (fun N : ℕ => signProbability N E)=O[atTop] g := by
    refine isBigO_iff.mpr ⟨2*(L:ℝ)^2*(8*(L:ℝ))^r,?_⟩
    filter_upwards [eventually_ge_atTop 1,hsmall] with N hN hs
    have hb := signProbability_cyclotomic_degree_range_le hN hr hs
    have hp := signProbability_nonneg N E
    have hg : 0≤g N := by dsimp [g]; positivity
    simp only [Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hg]
    calc
      _ ≤ 2*(L:ℝ)^2*(8*(L:ℝ)/Real.sqrt (N:ℝ))^r := hb
      _ = _ := by dsimp [g]; rw [div_pow]; ring
  have hinv : (fun N : ℕ => ((N:ℝ)^(r+1))⁻¹)=O[atTop] g := by
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (1:ℝ)≤N := by exact_mod_cast hN
    have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsN : Real.sqrt (N:ℝ)≤N := by
      have he := Real.sq_sqrt (Nat.cast_nonneg N)
      nlinarith [Real.sqrt_nonneg (N:ℝ)]
    have hpower : (Real.sqrt (N:ℝ))^r≤(N:ℝ)^(r+1) :=
      (pow_le_pow_left₀ hs.le hsN r).trans (pow_le_pow_right₀ hn (by omega))
    have hg : 0≤g N := by dsimp [g]; positivity
    have hi : (0:ℝ)≤((N:ℝ)^(r+1))⁻¹ := by positivity
    simp only [Real.norm_eq_abs,abs_of_nonneg hi,abs_of_nonneg hg,one_mul]
    simpa only [g,one_div] using one_div_le_one_div_of_le (pow_pos hs r) hpower
  have hhigh : (fun N : ℕ => signProbability N F)=O[atTop] g :=
    (signProbability_cyclotomic_degree_tail_isBigO (r+1)).trans hinv
  have hsum := hlow.add hhigh
  have hall : (fun N : ℕ => signProbability N (fun p => ∃ k,r≤k.totient ∧ cyclotomic k ℤ ∣ p))=O[atTop] g := by
    refine (IsBigO.of_norm_eventuallyLE (Filter.Eventually.of_forall (fun N => ?_))).trans hsum
    have hp := signProbability_nonneg N (fun p => ∃ k,r≤k.totient ∧ cyclotomic k ℤ ∣ p)
    have hsum0 := add_nonneg (signProbability_nonneg N E) (signProbability_nonneg N F)
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hsum0]
    apply (show signProbability N (fun p => ∃ k,r≤k.totient ∧ cyclotomic k ℤ ∣ p)≤
      signProbability N (fun p => E p ∨ F p) from uniformProbability_mono (by
        rintro v ⟨k,hk,hd⟩
        by_cases hL : k.totient<L
        · exact Or.inl ⟨k,hk,hL,hd⟩
        · exact Or.inr ⟨k,by omega,hd⟩)).trans
    exact signProbability_or_le_add N E F
  apply hall.congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact inv_sqrt_pow_eq_rpow N r (by omega)

#print axioms signProbability_cyclotomic_degree_tail_half_isBigO
end AiMath.Littlewood
