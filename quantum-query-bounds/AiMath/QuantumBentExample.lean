module

public import AiMath.QuantumBentAutocorrelation
public import AiMath.QuantumBentCounting
public import AiMath.QuantumParallelFourierDimensions

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Classical OdlyzkoPoonen

/-- The Boolean function binomial(Hamming weight,2) modulo two. -/
noncomputable def symmetricBentFunction (n : ℕ) (x : Cube n) : Bool :=
  decide ((Nat.choose (trueBitCount x) 2:ZMod 2)≠0)

/-- Identification with the exact sign convention used by the quantum model. -/
theorem symmetricBentFunction_sign (n : ℕ) (x : Cube n) :
    bitSign (symmetricBentFunction n x)=symmetricBentSign x := by
  rw [symmetricBentFunction,←symmetricQuadratic_eq_choose_count]
  simp only [bitSign,symmetricBentSign,binaryCharacter,decide_eq_true_eq]
  split_ifs <;> simp_all

theorem symmetricBentFunction_autocorrelation {n : ℕ} (hn : Even n) (z : Cube n) :
    realAutocorrelation (fun x => bitSign (symmetricBentFunction n x)) z=
      if z=(fun _ => false) then 1 else 0 := by
  simp only [symmetricBentFunction_sign]
  exact symmetricBentSign_autocorrelation hn z

theorem symmetricBentFunction_flat {n : ℕ} (hn : Even n) (S : Finset (Fin n)) :
    (fourier (fun x => bitSign (symmetricBentFunction n x)) S)^2=1/(2:ℝ)^n := by
  simp only [symmetricBentFunction_sign]
  exact symmetricBentSign_fourier_flat hn S

theorem symmetricBentFunction_kappa {n : ℕ} (hn : Even n) :
    realFourierKappa (fun x => bitSign (symmetricBentFunction n x))=1 := by
  have he (S : Finset (Fin n)) :
      (fourier (fun x => bitSign (symmetricBentFunction n x)) S)^4=(1/(2:ℝ)^n)^2 := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,symmetricBentFunction_flat hn]
  simp only [realFourierKappa,he,Finset.sum_const,Finset.card_univ,
    Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hN : (2:ℝ)^n≠0 := by positivity
  field_simp

#print axioms symmetricBentFunction_autocorrelation
#print axioms symmetricBentFunction_flat
#print axioms symmetricBentFunction_kappa
end AiMath.Quantum
