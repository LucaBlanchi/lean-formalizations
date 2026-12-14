module

public import AiMath.LittlewoodLinearIntersectionMass
public import AiMath.LittlewoodOddCoefficientEvents

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The factor Φ₄ requires a coefficient count divisible by four,
not merely an even count. This is the samplewise table entry in §4. -/
theorem fullSign_cyclotomic_four_count_dvd {M : ℕ} (w : Fin M → Bool)
    (hd : cyclotomic 4 ℤ∣fullSignPolynomial w) : 4∣M := by
  rcases Nat.even_or_odd M with hM | hM
  · obtain ⟨m,hm⟩ := hM
    have he : M=2*m := by omega
    clear hm
    subst M
    let v := quarterTurnSignWord w
    have hfour : cyclotomic 4 ℤ∣fullSignPolynomial (quarterTurnSignWord v) := by
      simpa only [v,quarterTurnSignWord_involutive (2*m) w] using hd
    have hparity := (cyclotomic_four_quarter_iff v).mp hfour
    have hlin := (linear_factors_full_iff v).mpr hparity
    have hblock := (linear_pair_equal_residue_blocks_iff m v).mp hlin 0
    rw [fullSignPolynomial_eval_one] at hblock
    have hmeven : Even m := ⟨trueBitCount (residueBlockWordEquiv 2 m (by omega) v 0),by omega⟩
    obtain ⟨r,hr⟩ := hmeven
    exact ⟨r,by omega⟩
  · exact False.elim ((fullSign_no_one_two_four_of_odd hM w).2.2 hd)

theorem sign_cyclotomic_four_count_dvd {n : ℕ} (w : Fin n → Bool)
    (hd : cyclotomic 4 ℤ∣signPolynomial w) : 4∣n+1 := by
  let v : Fin (n+1) → Bool := Fin.snoc w false
  have he : fullSignPolynomial v=signPolynomial w := by
    simpa [v,sign] using fullSignPolynomial_normalized false w
  exact fullSign_cyclotomic_four_count_dvd v (he.symm ▸ hd)

/-- The exact equality with the linear intersection turns the joint-mass
formula into the same formula for Φ₄. -/
theorem signProbability_cyclotomic_four_mass {n m : ℕ} (hN : n+1=2*m) :
    signProbability n (fun p => cyclotomic 4 ℤ∣p)=(balancedSignMass m)^2 := by
  rw [signProbability_cyclotomic_four_eq_linear_intersection]
  exact signProbability_linear_pair_mass hN

#print axioms sign_cyclotomic_four_count_dvd
end AiMath.Littlewood
