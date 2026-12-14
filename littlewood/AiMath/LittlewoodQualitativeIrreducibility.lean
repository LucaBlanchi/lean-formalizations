module

public import AiMath.LittlewoodCyclotomicTruncation
public import AiMath.LittlewoodMainProbability
public import OdlyzkoPoonen.Analysis.LogarithmicDomination

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter
open scoped Topology Classical

/-- Even the full union of positive cyclotomic orders has probability tending
to zero. This uses sign-model residue estimates, not the binary probability law. -/
theorem signProbability_cyclotomic_tendsto_zero :
    Tendsto (fun N : ℕ => signProbability N HasCyclotomicDivisor) atTop (𝓝 0) := by
  let L := fun n => scaledCyclotomicCutoff 2 n
  have hmid : Tendsto (fun n : ℕ => 16*(L n:ℝ)^3/Real.sqrt (n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc,L] using
      ((scaledCyclotomicCutoff_pow_isLittleO_sqrt 2 3).tendsto_div_nhds_zero).const_mul 16
  have hinv : Tendsto (fun n : ℕ => 4/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun n : ℕ => 16*(L n:ℝ)^3/Real.sqrt (n:ℝ)+4/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using hmid.add hinv
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => signProbability_nonneg n _)) ?_ hup
  filter_upwards [eventually_ge_atTop 1,eventually_scaledCyclotomicCutoff_scale_le_one 2] with n hn hs
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hevent : signProbability n HasCyclotomicDivisor≤
      signProbability n (fun p => ∃ k,1≤k.totient ∧ cyclotomic k ℤ ∣ p) := by
    apply uniformProbability_mono
    rintro w ⟨k,hk,hd⟩
    exact ⟨k,Nat.totient_pos.mpr hk,hd⟩
  have hb := signProbability_cyclotomic_degree_at_least_le hn (by omega : 1≤1) hs
  have hhigh := cyclotomic_high_scaled_bound (R:=1) hn
  have hhigh' : 4*(n:ℝ)^2/(2:ℝ)^L n≤4/(n:ℝ) := by
    apply (le_div_iff₀ hnR).mpr
    simpa only [pow_one,L] using hhigh
  calc
    _ ≤ _ := hevent.trans hb
    _ = 16*(L n:ℝ)^3/Real.sqrt (n:ℝ)+4*(n:ℝ)^2/(2:ℝ)^L n := by
      dsimp only [L]
      ring
    _ ≤ _ := add_le_add le_rfl hhigh'

/-- The noncyclotomic remainder of Theorem 1.1 is the whole polynomial when
no cyclotomic divisor is present. -/
theorem irreducible_of_good_remainder_of_no_cyclotomic {N : ℕ} {P : ℤ[X]}
    (hgood : HasSignIrreducibleNoncyclotomicPartBelow N P)
    (hcyc : ¬HasCyclotomicDivisor P) : Irreducible P := by
  obtain ⟨Φ,R,hPR,hΦ,hR,hirr,_hRcyc,_hdeg⟩ := hgood
  have hΦP : Φ ∣ P := ⟨R,hPR⟩
  have hΦdeg : Φ.natDegree=0 := by
    by_contra hn
    have hΦcyc := hΦ.hasCyclotomicDivisor_of_monic_nonconstant_dvd hΦ.monic
      (by omega : 0<Φ.natDegree) dvd_rfl
    exact hcyc (hΦcyc.of_dvd hΦP)
  have hΦone := hΦ.monic.natDegree_eq_zero.mp hΦdeg
  rw [hΦone,one_mul] at hPR
  exact hPR ▸ hirr

/-- A logarithmic exponential is eventually smaller than 1/N. -/
theorem eventually_logarithmic_exponential_le_inv {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-c*N/Real.log (N:ℝ)^4)≤1/(N:ℝ) := by
  filter_upwards [eventually_ge_atTop 2,eventually_log_pow_le_nat_div_log_pow 1 hc 1 4] with N hN hdom
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : Real.exp (-c*N/Real.log (N:ℝ)^4)≤Real.exp (-Real.log (N:ℝ)) := by
    apply Real.exp_le_exp.mpr
    simp only [pow_one,one_mul] at hdom
    simpa only [neg_mul,neg_div] using neg_le_neg hdom
  simpa only [Real.exp_neg,Real.exp_log hN0,one_div] using he

/-- The qualitative assertion at the end of Corollary 1.2. The sharper
arithmetic expansions of that corollary are separate targets. -/
theorem signProbability_irreducible_tendsto_one :
    Tendsto (fun N : ℕ => signProbability N (fun p => Irreducible p)) atTop (𝓝 1) := by
  obtain ⟨c,C,hc,hC,hmain,_htail⟩ := theorem_11
  have hinv : Tendsto (fun N : ℕ => C/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => C/(N:ℝ)+signProbability N HasCyclotomicDivisor) atTop (𝓝 0) := by
    simpa only [add_zero] using hinv.add signProbability_cyclotomic_tendsto_zero
  have hbad : Tendsto (fun N : ℕ => signProbability N (fun p => ¬Irreducible p)) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun N => signProbability_nonneg N _)) ?_ hup
    filter_upwards [eventually_ge_atTop 2,eventually_logarithmic_exponential_le_inv hc] with N hN he
    calc
      _ ≤ uniformProbability (fun v : Fin N → Bool =>
          ¬HasSignIrreducibleNoncyclotomicPartBelow N (signPolynomial v) ∨ HasCyclotomicDivisor (signPolynomial v)) := by
        apply uniformProbability_mono
        intro v hv
        by_cases hg : HasSignIrreducibleNoncyclotomicPartBelow N (signPolynomial v)
        · right
          by_contra hcyc
          exact hv (irreducible_of_good_remainder_of_no_cyclotomic hg hcyc)
        · exact Or.inl hg
      _ ≤ uniformProbability (fun v : Fin N → Bool => ¬HasSignIrreducibleNoncyclotomicPartBelow N (signPolynomial v))+
          signProbability N HasCyclotomicDivisor := uniformProbability_or_le_add _ _
      _ ≤ C*Real.exp (-c*N/Real.log (N:ℝ)^4)+signProbability N HasCyclotomicDivisor :=
        add_le_add (hmain N hN) le_rfl
      _ ≤ _ := by
        simpa only [mul_one_div] using add_le_add (mul_le_mul_of_nonneg_left he hC.le) le_rfl
  have hfinal := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub hbad
  have heq : (fun N : ℕ => (1:ℝ)-signProbability N (fun p => ¬Irreducible p))=
      (fun N : ℕ => signProbability N (fun p => Irreducible p)) := by
    funext N
    dsimp only [signProbability]
    rw [uniformProbability_not]
    ring
  rw [heq] at hfinal
  simpa only [sub_zero] using hfinal

#print axioms signProbability_cyclotomic_tendsto_zero
#print axioms signProbability_irreducible_tendsto_one
end AiMath.Littlewood
