module

public import AiMath.LittlewoodMahlerAmplifiedBudget
public import OdlyzkoPoonen.Analysis.QuantitativeMahlerLargeDegree

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter
open scoped Classical BigOperators Topology

/-- The node budget still holds when k is as large as 2L². -/
theorem amplified_mahler_node_log_budget {d L k s : ℝ} (hd : 1≤d)
    (hLd : Real.log d=L) (hL : 1≤L) (hk : L≤k) (hkup : k≤2*L^2)
    (hs : 0≤s) (hsup : s≤16*L^2) :
    0≤Real.log (d*(k+s)) ∧ Real.log (d*(k+s))≤32*L := by
  have hd0 : 0<d := by linarith
  have hL0 : 0<L := by linarith
  have hks : 1≤k+s := by linarith
  have hks0 : 0<k+s := by linarith
  have hksup : k+s≤18*L^2 := by linarith
  refine ⟨Real.log_nonneg (by nlinarith),?_⟩
  rw [Real.log_mul hd0.ne' hks0.ne',hLd]
  have hb := Real.log_le_log hks0 hksup
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hL0.ne'),Real.log_pow] at hb
  have h18 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)
  have hl := Real.log_le_sub_one_of_pos hL0
  norm_num at hb h18
  linarith

/-- A fixed amplification of the repeated root block gives coefficient
2 in the inverse-cubic-log Mahler bound. The enormous threshold is
irrelevant here; it is uniform and chosen before the polynomial. -/
theorem exists_threshold_amplified_mahler_large_degree :
    ∃ D : ℕ, 2≤D ∧ ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (Int.castRingHom ℚ)) → J.coeff 0≠0 →
      (¬HasCyclotomicDivisor J) → D≤J.natDegree →
        2/Real.log (J.natDegree:ℝ)^3≤Real.log (J.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨N,_hN,hw⟩ := exists_threshold_good_root_power_prime_weight
  have ht : Tendsto (fun d : ℕ => Real.log (d:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htt := Real.tendsto_log_atTop.comp ht
  have he : ∀ᶠ d : ℕ in atTop, 2≤d ∧ 37152≤Real.log (d:ℝ) ∧
      100000000≤Real.log (Real.log (d:ℝ)) ∧ (N:ℝ)≤Real.log (d:ℝ) := by
    filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop 37152,
      htt.eventually_ge_atTop 100000000,ht.eventually_ge_atTop (N:ℝ)] with d hd hL hll hN
    exact ⟨hd,hL,hll,hN⟩
  obtain ⟨D,hD⟩ := eventually_atTop.mp he
  refine ⟨max 2 D,le_max_left _ _,?_⟩
  intro J hJ hirr hconst hcyc hdeg
  obtain ⟨hd2,hL,hlog,hNL⟩ := hD J.natDegree ((le_max_right _ _).trans hdeg)
  let L := Real.log (J.natDegree:ℝ)
  let k : ℕ := Nat.ceil (37152*L)
  let n : ℕ := Nat.ceil (L^2*Real.log L)
  let t := goodRootPowerPrimes J n (8*n)
  have hL1 : 1≤L := by dsimp [L]; linarith
  have hlog3040 : 3040≤Real.log L := by dsimp [L]; linarith
  obtain ⟨_,_,hnlo,hnup,hLn,hn1⟩ := mahler_parameter_ceil_bounds hL1 hlog3040
  have hklo : 37152*L≤(k:ℝ) := Nat.le_ceil _
  have hkup : (k:ℝ)≤74304*L := by
    have h := Nat.ceil_lt_add_one (by positivity : 0≤37152*L)
    dsimp [k]
    linarith
  have hkL : (k:ℝ)≤2*L^2 := by dsimp [L] at hklo hkup ⊢; nlinarith
  have hkLlo : L≤(k:ℝ) := by nlinarith
  have hk : 0<k := by
    have : (0:ℝ)<k := by nlinarith
    exact_mod_cast this
  have hnN : N≤n := by have : (N:ℝ)≤n := hNL.trans hLn; exact_mod_cast this
  have hn : 1<n := by exact_mod_cast hn1
  have hdreal : (0:ℝ)<J.natDegree := by exact_mod_cast (show 0<J.natDegree by omega)
  have hbad : Real.log (2*(J.natDegree:ℝ)^4)≤(n:ℝ)/2 :=
    mahler_bad_prime_log_budget hdreal rfl hL1 hlog3040 hnlo
  have hw' : (n:ℝ)/2≤∑ p∈t,Real.log (p:ℝ) := hw hJ hirr hconst n hnN hbad
  have hlog1 : 1≤Real.log L := by dsimp [L]; linarith
  have hs : (t.card:ℝ)≤16*L^2 :=
    mahler_prime_card_budget hL1 hlog1 hnlo hnup (card_goodRootPowerPrimes_le J hn)
  have hsum : (∑ p∈t,(p:ℝ))≤(t.card:ℝ)*(8*(n:ℝ)) := by
    have h : ((∑ p∈t,p:ℕ):ℝ)≤((t.card*(8*n):ℕ):ℝ) := Nat.cast_le.mpr (sum_goodRootPowerPrimes_le J n)
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] using h
  have hS : (∑ p∈t,(p:ℝ))≤256*L^4*Real.log L :=
    mahler_prime_sum_budget hL1 hlog1 hnup (Nat.cast_nonneg _) hs hsum
  have hd1 : (1:ℝ)≤J.natDegree := by exact_mod_cast (show 1≤J.natDegree by omega)
  obtain ⟨hB,hBup⟩ := amplified_mahler_node_log_budget hd1 rfl hL1 hkLlo hkL (Nat.cast_nonneg _) hs
  have hp : ∀ p : t,(p:ℕ).Prime := fun p => (mem_goodRootPowerPrimes.mp p.property).1
  have hsep : ∀ p : t,∀ a∈(J.map (Int.castRingHom ℂ)).roots,
      ∀ b∈(J.map (Int.castRingHom ℂ)).roots,a^(p:ℕ)=b^(p:ℕ) → a=b :=
    fun p => (mem_goodRootPowerPrimes.mp p.property).2.2.2
  have hmain := prime_family_mahler_log_inequality hJ hirr hconst hcyc
    (fun p : t => (p:ℕ)) Subtype.val_injective hp hsep hk
  have hwcoe : (∑ p : t,Real.log ((p:ℕ):ℝ))=∑ p∈t,Real.log (p:ℝ) :=
    Finset.sum_coe_sort t (fun p : ℕ => Real.log (p:ℝ))
  rw [hwcoe] at hmain
  simp only [Fintype.card_coe,Finset.sum_coe_sort] at hmain
  have hlower : (k:ℝ)*(n:ℝ)/2≤(k:ℝ)*∑ p∈t,Real.log (p:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg k : (0:ℝ)≤k)
    linarith
  exact mahler_amplified_parameter_budget hL hlog hklo hkup hnlo (Nat.cast_nonneg _)
    hs hS hB hBup (Real.log_nonneg (one_le_mahlerMeasure_of_ne_zero hJ.ne_zero)) (hlower.trans hmain)

#print axioms exists_threshold_amplified_mahler_large_degree
end AiMath.Littlewood
