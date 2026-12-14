module

public import AiMath.LittlewoodAperiodicCorrelation
public import AiMath.LittlewoodSignPolynomialFacts
public import AiMath.LittlewoodTargets

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The four trivial sequences for a fixed coefficient window. -/
def NontrivialSignReversal (n : ℕ) (p q : ℤ[X]) : Prop :=
  q≠p ∧ q≠-p ∧ q≠reflect n p ∧ q≠-reflect n p

/-- Competitors are arbitrary integer coefficient windows of length n+1,
including those initially allowed to have zero endpoint entries. -/
def HasAperiodicCompetitor (n : ℕ) (p : ℤ[X]) : Prop :=
  ∃ q : ℤ[X], q.natDegree≤n ∧
    (∀ k : ℕ,k≤n → aperiodicCorrelation n q k=aperiodicCorrelation n p k) ∧
    NontrivialSignReversal n p q

theorem nontrivialSignReversal_neg_competitor {n : ℕ} {p q : ℤ[X]}
    (h : NontrivialSignReversal n p q) : NontrivialSignReversal n p (-q) := by
  have hneg (r : ℤ[X]) (he : -q=r) : q=-r := by
    simpa only [neg_neg] using congrArg (fun u : ℤ[X] => -u) he
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    exact h.2.1 (hneg p he)
  · intro he
    exact h.1 (by simpa only [neg_neg] using hneg (-p) he)
  · intro he
    exact h.2.2.2 (hneg (reflect n p) he)
  · intro he
    exact h.2.2.1 (by simpa only [neg_neg] using hneg (-reflect n p) he)

theorem hasAperiodicCompetitor_neg (n : ℕ) (p : ℤ[X]) :
    HasAperiodicCompetitor n (-p) ↔ HasAperiodicCompetitor n p := by
  unfold HasAperiodicCompetitor NontrivialSignReversal
  simp only [aperiodicCorrelation,coeff_neg,neg_mul_neg,reflect_neg,neg_neg]
  constructor <;> rintro ⟨q,hq,hc,h₁,h₂,h₃,h₄⟩ <;> exact ⟨q,hq,hc,h₂,h₁,h₄,h₃⟩

/-- Endpoint normalization derives monicity from the last lag. It does
not assume that the integer competitor already has sign endpoints. -/
theorem aperiodic_competitor_implies_integral_competitor {n : ℕ} {p : ℤ[X]}
    (hp : p.Monic) (hpn : p.natDegree=n) (hp0 : p.coeff 0=1 ∨ p.coeff 0=-1)
    (h : HasAperiodicCompetitor n p) : HasIntegralCompetitor n p := by
  obtain ⟨q,hqn,hcorr,hnt⟩ := h
  have htop : p.coeff n=1 := by rw [← hpn]; exact hp.coeff_natDegree
  have hprod : q.coeff 0*q.coeff n=p.coeff 0 := by
    have h := hcorr n (le_refl _)
    rw [aperiodicCorrelation_last_lag,aperiodicCorrelation_last_lag,htop,mul_one] at h
    exact h
  have hpu : IsUnit (p.coeff 0) := Int.isUnit_iff.mpr hp0
  have hqu : IsUnit (q.coeff n) := isUnit_of_mul_isUnit_right (hprod.symm ▸ hpu)
  have hqsign : q.coeff n=1 ∨ q.coeff n=-1 := Int.isUnit_iff.mp hqu
  have hqne : q.coeff n≠0 := by rcases hqsign with hq | hq <;> rw [hq] <;> norm_num
  have hqdeg : q.natDegree=n := Nat.le_antisymm hqn (le_natDegree_of_ne_zero hqne)
  have he : q*q.reverse=p*p.reverse := by
    have h := (aperiodicCorrelation_eq_iff_ambient_product hqn hpn.le).mp hcorr
    change q*reflect q.natDegree q=p*reflect p.natDegree p
    simpa only [ambientAutocorrelation,hqdeg,hpn] using h
  have hnormalized : ∃ r : ℤ[X], r.Monic ∧ r.natDegree=n ∧
      r*r.reverse=p*p.reverse ∧ NontrivialSignReversal n p r := by
    rcases hqsign with hq | hq
    · refine ⟨q,?_,hqdeg,he,hnt⟩
      change q.coeff q.natDegree=1
      rw [hqdeg,hq]
    · refine ⟨-q,?_,by simpa only [natDegree_neg] using hqdeg,?_,nontrivialSignReversal_neg_competitor hnt⟩
      · rw [Monic,leadingCoeff_neg,leadingCoeff,hqdeg,hq]
        norm_num
      · simpa only [reverse_neg,neg_mul_neg] using he
  obtain ⟨r,hr,hrn,he,hntr⟩ := hnormalized
  refine ⟨r,hr,hrn,he,hntr.1,?_⟩
  rcases hp0 with h0 | h0
  · simpa only [normalizedReciprocal,h0,C_1,one_mul,reverse,hpn] using hntr.2.2.1
  · simpa only [normalizedReciprocal,h0,map_neg,C_1,neg_one_mul,reverse,hpn] using hntr.2.2.2

#print axioms aperiodic_competitor_implies_integral_competitor
end AiMath.Littlewood
