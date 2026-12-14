module

public import AiMath.LittlewoodManuscriptResults

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

@[expose] public section

/-!
# Irreducibility of random Littlewood polynomials

The polynomial has degree n and leading coefficient one. Its n remaining
coefficients are independent fair signs. For sequences we randomize all n+1
signs. In both models an alternative may have arbitrary integer entries.
-/

namespace Littlewood
open Polynomial Filter Asymptotics
open scoped Classical Topology

/-- Uniform probability of an event on a finite sample space. -/
noncomputable def probability {α : Type*} [Fintype α] (E : α → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / Fintype.card α

/-- The two signs, with true encoding minus one. -/
def bitSign (b : Bool) : ℤ := if b then -1 else 1

/-- The sign word supplies the coefficients in increasing order below the monic term. -/
noncomputable def polynomial {n : ℕ} (w : Fin n → Bool) : ℤ[X] :=
  ofFn n (fun i => bitSign (w i)) + X^n

/-- Probability of a polynomial event under n independent fair signs. -/
noncomputable def chance (n : ℕ) (E : ℤ[X] → Prop) : ℝ :=
  probability (fun w : Fin n → Bool => E (polynomial w))

/-- A product of cyclotomic polynomials of positive index, allowing repetitions and the empty product. -/
def cyclotomicProduct (P : ℤ[X]) : Prop :=
  ∃ ks : List ℕ, (∀ k ∈ ks, 0 < k) ∧ P = (ks.map (fun k => cyclotomic k ℤ)).prod

/-- After removing the cyclotomic factors, the remaining monic polynomial is irreducible over ℚ. -/
def goodPart (P : ℤ[X]) : Prop :=
  ∃ Φ I : ℤ[X], P = Φ*I ∧ cyclotomicProduct Φ ∧ I.Monic ∧
    Irreducible (I.map (Int.castRingHom ℚ)) ∧ ¬(∃ k : ℕ, 0 < k ∧ cyclotomic k ℤ ∣ I)

/-- Theorem 1.1. A cyclotomic product divisor of degree at least L exists
exactly when the full cyclotomic part has degree at least L, with multiplicity. -/
theorem noncyclotomic_part :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 2 ≤ n → 1 - C*Real.exp (-c*n/Real.log (n:ℝ)^4) ≤ chance n goodPart) ∧
      (∀ n L : ℕ, 1 ≤ L → L ≤ n →
        chance n (fun P => ∃ Φ : ℤ[X], cyclotomicProduct Φ ∧ Φ ∣ P ∧ L ≤ Φ.natDegree)
          ≤ C*Real.exp (-c*L)) := by
  obtain ⟨c,C,hc,hC,hmain,htail⟩ := AiMath.Littlewood.theorem_11
  refine ⟨c,C,hc,hC,?_,fun n L _ _ => htail n L⟩
  intro n hn
  have hb := hmain n hn
  rw [OdlyzkoPoonen.uniformProbability_not] at hb
  have hg := sub_le_comm.mp hb
  apply hg.trans
  apply OdlyzkoPoonen.uniformProbability_mono
  intro w hw
  obtain ⟨Φ,I,hPI,hΦ,hI,hirr,hcyc,_⟩ := hw
  exact ⟨Φ,I,hPI,hΦ,hI,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast hI.isPrimitive).mp hirr,hcyc⟩

/-- The irreducibility probability tends to one over all degrees. -/
theorem irreducibility :
    Tendsto (fun n => chance n (fun P => Irreducible (P.map (Int.castRingHom ℚ))))
      atTop (𝓝 1) := by
  exact AiMath.Littlewood.signProbability_rational_irreducible_tendsto_one

/-- Reducibility probability over ℚ for monic degree n. -/
noncomputable def reducibility (n : ℕ) : ℝ :=
  chance n (fun P => ¬Irreducible (P.map (Int.castRingHom ℚ)))

/-- The two leading terms, with indicators for divisibility of n+1 by two and three. -/
noncomputable def mainTerm (n : ℕ) : ℝ :=
  (if 2 ∣ n+1 then 2*Real.sqrt (2/(Real.pi*((n+1:ℕ):ℝ))) else 0) +
  (if 3 ∣ n+1 then 4*Real.sqrt 3/(Real.pi*((n+1:ℕ):ℝ)) else 0)

/-- Corollary 1.2. The arithmetic conditions concern the coefficient count n+1. -/
theorem asymptotics :
    ((fun n => reducibility n - mainTerm n) =O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2))) ∧
    ((fun n => reducibility n - mainTerm n)
      =O[atTop ⊓ Filter.principal {n : ℕ | Odd (n+1)}]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(2:ℝ)))) ∧
    (∀ ell : ℕ, ell.Prime → Odd ell →
      IsEquivalent (atTop ⊓ Filter.principal {n : ℕ | Odd (n+1) ∧ Nat.minFac (n+1) = ell})
        reducibility (fun n =>
          (2/Real.sqrt (ell:ℝ))*(2*(ell:ℝ)/(Real.pi*((n+1:ℕ):ℝ)))^(((ell-1:ℕ):ℝ)/2))) := by
  exact AiMath.Littlewood.corollary_12_quantitative

/-- A monic integer competitor of equal degree and reciprocal product, excluding the two trivial choices. -/
def competitor (n : ℕ) (P : ℤ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.Monic ∧ Q.natDegree = n ∧ Q*Q.reverse = P*P.reverse ∧
    Q ≠ P ∧ Q ≠ C (P.coeff 0) * P.reverse

/-- Theorem 1.3. All monic integral competitors of the same degree are allowed. -/
theorem reciprocal_products :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      ((Finset.univ.filter (fun w : Fin n → Bool =>
        competitor n (polynomial w))).card : ℝ) / 2^n ≤ C * Real.exp (-c*n) := by
  exact AiMath.Littlewood.theorem_13

/-- The sum of products at displacement k, without wraparound. -/
noncomputable def correlation (n : ℕ) (z : Fin (n+1) → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1-k), (ofFn (n+1) z).coeff j * (ofFn (n+1) z).coeff (j+k)

/-- Existence of an integer word with the same correlations outside the four trivial symmetries. -/
def ambiguous (n : ℕ) (w : Fin (n+1) → Bool) : Prop :=
  ∃ z : Fin (n+1) → ℤ,
    (∀ k : ℕ, k ≤ n → correlation n z k = correlation n (fun i => bitSign (w i)) k) ∧
    z ≠ (fun i => bitSign (w i)) ∧ z ≠ (fun i => -bitSign (w i)) ∧
    z ≠ (fun i => bitSign (w i.rev)) ∧ z ≠ (fun i => -bitSign (w i.rev))

/-- Aperiodic autocorrelation determines a sign word among integer words
of the same length up to sign and reversal, with exponentially small error. -/
theorem autocorrelation :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      probability (ambiguous n) ≤ C*Real.exp (-c*n) := by
  exact AiMath.Littlewood.integer_sequence_uniqueness_exponential_probability

end Littlewood
