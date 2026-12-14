module

public import AiMath.QuantumAddressedDiscrepancy
public import AiMath.QuantumSpectralTail

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def addressedMissingIndicator (n q : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S ∉ cutoff n q then 1 else 0

private theorem missing_sum (n q : ℕ) (g : Finset (Fin n) → ℝ) :
    (∑ T : MissingFourier n q, g T.val) = ∑ T, if T ∉ cutoff n q then g T else 0 := by
  have hh := Finset.sum_subtype (F:=inferInstanceAs (Fintype (MissingFourier n q))) (p:=fun T : Finset (Fin n) => T ∉ cutoff n q) (Finset.univ.filter (fun T => T ∉ cutoff n q))
    (fun T => by simp) g
  simpa only [Finset.sum_filter] using hh.symm

theorem addressed_missing_norm (n q : ℕ) :
    (∑ S, (addressedMissingIndicator n q S)^2) = Fintype.card (MissingFourier n q) := by
  have hh := missing_sum n q (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro S _
  simp only [addressedMissingIndicator]
  split_ifs <;> norm_num

theorem addressed_tail_eq (n q : ℕ) (F : Cube n → ℝ) :
    spectralTailMass F q = ∑ S, ((fourierSquareKernel F *ᵥ addressedMissingIndicator n q) S)^2 := by
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  rw [missing_sum n q (fun T => (signFourierMatrix F S T)^2)]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro T _
  simp [addressedMissingIndicator,fourierSquareKernel]

/-- A deterministic tail estimate from a comparison multiplier, retaining
only a harmless factor two in each squared norm. -/
theorem addressed_tail_bound (n q : ℕ) (F : Cube n → ℝ) (a : Cube n → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ z, |realAutocorrelation F z-a z| ≤ ε) :
    spectralTailMass F q ≤
      2 * (∑ S, ((addressedSpectralKernel a *ᵥ addressedMissingIndicator n q) S)^2) +
      2*ε^2 * Fintype.card (MissingFourier n q) := by
  let v := addressedMissingIndicator n q
  have hd := addressed_spectral_discrepancy F a ε hε h v
  have he : (∑ S, ((fourierSquareKernel F *ᵥ v) S)^2) ≤
      2*(∑ S, ((addressedSpectralKernel a *ᵥ v) S)^2) +
      2*(∑ S, (((fourierSquareKernel F-addressedSpectralKernel a) *ᵥ v) S)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    simp only [Matrix.sub_mulVec,Pi.sub_apply]
    nlinarith [sq_nonneg ((fourierSquareKernel F *ᵥ v) S-
      2*(addressedSpectralKernel a *ᵥ v) S)]
  rw [addressed_tail_eq]
  change _ ≤ _
  apply he.trans
  rw [addressed_missing_norm] at hd
  nlinarith

#print axioms addressed_tail_bound
end AiMath.Quantum
