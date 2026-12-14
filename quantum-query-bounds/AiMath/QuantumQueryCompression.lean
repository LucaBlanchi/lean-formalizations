module

public import AiMath.QuantumQueryBit
public import AiMath.Quantum

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- A restriction estimate for every low-degree amplitude transfers to any
finite sum of squared amplitudes, with no bound on its number of terms. -/
theorem sos_restriction_mass {n q : ℕ} {κ : Type*} [Fintype κ]
    (A : Finset (Cube n)) (β : ℝ) (a : κ → Cube n → ℂ)
    (ha : ∀ j, a j ∈ fourierSpace n q)
    (hrestrict : ∀ g ∈ fourierSpace n q,
      (∑ x ∈ A, Complex.normSq (g x)) ≤ β * ∑ x, Complex.normSq (g x)) :
    (∑ x ∈ A, ∑ j, Complex.normSq (a j x)) ≤
      β * ∑ x, ∑ j, Complex.normSq (a j x) := by
  calc
    _ = ∑ j, ∑ x ∈ A, Complex.normSq (a j x) := Finset.sum_comm
    _ ≤ ∑ j, β * ∑ x, Complex.normSq (a j x) := by
      exact Finset.sum_le_sum (fun j _ => hrestrict (a j) (ha j))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- The restriction estimate is applied to amplitudes actually produced by a
bit-oracle circuit and a fixed measurement operator. -/
theorem BitCircuit.acceptance_restriction {n q : ℕ} {κ : Type*} [Fintype κ]
    {ψ : Cube n → κ → ℂ} (h : BitCircuit n κ q ψ)
    (W : κ → κ → ℂ) (A : Finset (Cube n)) (β : ℝ)
    (hrestrict : ∀ g ∈ fourierSpace n q,
      (∑ x ∈ A, Complex.normSq (g x)) ≤ β * ∑ x, Complex.normSq (g x)) :
    (∑ x ∈ A, acceptance W ψ x) ≤ β * ∑ x, acceptance W ψ x := by
  obtain ⟨a,ha,he⟩ := h.acceptance_sos W
  simpa only [he] using sos_restriction_mass A β a ha hrestrict

/-- Finite counting-measure compression. All error hypotheses are explicit
pointwise acceptance bounds, rather than the desired final inequality. -/
theorem compression_of_restriction {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Finset Ω) (p : Ω → ℝ) (β e : ℝ)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hA : A.Nonempty)
    (hrestrict : (∑ x ∈ A, p x) ≤ β * ∑ x, p x)
    (hyes : ∀ x ∈ A, 1-e ≤ p x)
    (hno : ∀ x ∉ A, p x ≤ e) :
    (1-β)*(A.card : ℝ) /
      ((1-β)*(A.card : ℝ)+β*((Fintype.card Ω : ℝ)-A.card)) ≤ e := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast A.card_pos.mpr hA
  have hcompl : (0 : ℝ) ≤ (Fintype.card Ω : ℝ)-A.card := by
    exact sub_nonneg.mpr (by exact_mod_cast Finset.card_le_univ A)
  have hden : 0 < (1-β)*(A.card : ℝ)+β*((Fintype.card Ω : ℝ)-A.card) := by positivity
  have hy : (A.card : ℝ)*(1-e) ≤ ∑ x ∈ A, p x := by
    have hh := Finset.sum_le_sum (s := A) (f := fun _ => 1-e) hyes
    rw [Finset.sum_const, nsmul_eq_mul] at hh
    exact hh
  have hn : (∑ x ∈ Aᶜ, p x) ≤ ((Fintype.card Ω : ℝ)-A.card)*e := by
    have hh := Finset.sum_le_sum (s := Aᶜ) (f := p) (g := fun _ => e)
      (fun x hx => hno x (by simpa using hx))
    simpa [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)] using hh
  have hsplit : (∑ x ∈ A, p x)+(∑ x ∈ Aᶜ, p x) = ∑ x, p x :=
    Finset.sum_add_sum_compl A p
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_nonneg hβ (sub_nonneg.mpr hn),
    mul_nonneg (sub_nonneg.mpr hβ1.le) (sub_nonneg.mpr hy)]

/-- Complete compression implication from a restriction estimate on the actual
Fourier space and a bit circuit's per-input errors. The analytic implication
from a principal-projection norm bound to `hrestrict` is deliberately separate. -/
theorem BitCircuit.compression {n q : ℕ} {κ : Type*} [Fintype κ]
    {ψ : Cube n → κ → ℂ} (h : BitCircuit n κ q ψ)
    (W : κ → κ → ℂ) (A : Finset (Cube n)) (β e : ℝ)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hA : A.Nonempty)
    (hrestrict : ∀ g ∈ fourierSpace n q,
      (∑ x ∈ A, Complex.normSq (g x)) ≤ β * ∑ x, Complex.normSq (g x))
    (hyes : ∀ x ∈ A, 1-e ≤ acceptance W ψ x)
    (hno : ∀ x ∉ A, acceptance W ψ x ≤ e) :
    (1-β)*(A.card : ℝ) /
      ((1-β)*(A.card : ℝ)+β*((Fintype.card (Cube n) : ℝ)-A.card)) ≤ e := by
  exact compression_of_restriction A (acceptance W ψ) β e hβ hβ1 hA
    (h.acceptance_restriction W A β hrestrict) hyes hno

#print axioms BitCircuit.compression

end AiMath.Quantum
