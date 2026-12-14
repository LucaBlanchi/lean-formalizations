module

public import AiMath.LittlewoodOddCoefficientEvents
public import AiMath.LittlewoodCorollary12Expansion

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- The sole surviving intersection on odd coefficient counts has total
degree four, so its contribution has the full inverse-square order. -/
theorem three_six_intersection_isBigO :
    (fun n : ℕ => signProbability n (fun p => cyclotomic 3 ℤ ∣ p ∧ cyclotomic 6 ℤ ∣ p))=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(2:ℝ))) := by
  have hpos : ∀ k∈({3,6}:Finset ℕ),0<k := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> omega
  have hraw := signProbability_cyclotomic_intersection_isBigO {3,6} hpos
  have h : (fun n : ℕ => signProbability n (fun p => cyclotomic 3 ℤ ∣ p ∧ cyclotomic 6 ℤ ∣ p))=O[atTop]
      (fun n : ℕ => (n:ℝ)^(-(2:ℝ))) := by
    convert hraw using 1
    · funext n
      congr 1
      funext p
      apply propext
      simp
    · funext n
      congr 1
      norm_num [show Nat.totient 3=2 by decide,show Nat.totient 6=2 by decide]
  exact h.trans (nat_rpow_isBigO_add_one _)

/-- The improved remainder of Corollary 1.2 on odd coefficient counts.
The filter is the actual subsequence n+1 odd; no parity of n is substituted. -/
theorem corollary_12_odd_expansion : Corollary12OddExpansion := by
  let F : Filter ℕ := atTop ⊓ Filter.principal {n : ℕ | Odd (n+1)}
  have hF : F≤atTop := inf_le_left
  have hodd : ∀ᶠ n : ℕ in F,Odd (n+1) := by
    change ∀ᶠ n : ℕ in atTop ⊓ Filter.principal {n : ℕ | Odd (n+1)},Odd (n+1)
    rw [eventually_inf_principal]
    exact Filter.Eventually.of_forall (fun n hn => hn)
  have hR₀ := signProbability_reducible_finite_cyclotomic_approximation 4 (by omega)
  norm_num only [Nat.cast_ofNat,show -(4:ℝ)/2= -(2:ℝ) by norm_num] at hR₀
  have hR := (hR₀.trans (nat_rpow_isBigO_add_one (-(2:ℝ)))).mono hF
  have hp := (three_six_intersection_isBigO.const_mul_left (-1)).mono hF
  have hL : (fun n : ℕ => signProbability n (HasLowDegreeCyclotomicDivisor 4)-
      (signProbability n (fun p => cyclotomic 3 ℤ ∣ p)+signProbability n (fun p => cyclotomic 6 ℤ ∣ p)))=O[F]
        (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(2:ℝ))) := by
    apply hp.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hodd] with n hn
    rw [low_four_odd_probability_eq hn]
    ring
  have hquad := (signProbability_cyclotomic_three_asymptotic.add
    signProbability_cyclotomic_six_asymptotic).mono hF
  have hM : (fun n : ℕ =>
      (signProbability n (fun p => cyclotomic 3 ℤ ∣ p)+signProbability n (fun p => cyclotomic 6 ℤ ∣ p))-
        corollary12MainTerm n)=O[F] (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(2:ℝ))) := by
    apply hquad.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hodd] with n hn
    have hnot : ¬2 ∣ n+1 := by
      obtain ⟨a,ha⟩ := hn
      rintro ⟨b,hb⟩
      omega
    dsimp only [corollary12MainTerm]
    rw [if_neg hnot]
    split_ifs <;> ring
  have h := (hR.add hL).add hM
  unfold Corollary12OddExpansion
  convert! h using 1
  funext n
  ring

#print axioms corollary_12_odd_expansion
end AiMath.Littlewood
