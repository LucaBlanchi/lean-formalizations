module

public import AiMath.QuantumMatrixSpectralTrace

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Finite spectral interpolation transfers every function vanishing at zero
between the two Hermitian rectangular products. No continuity away from the
finite spectra is needed. -/
theorem rectangular_cfc_trace
    (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ)
    (hAB : (A * B).IsHermitian) (hBA : (B * A).IsHermitian)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    Matrix.trace (cfc f (A * B)) = Matrix.trace (cfc f (B * A)) := by
  let node : Option (ι ⊕ κ) → ℝ
    | none => 0
    | some (.inl i) => hAB.eigenvalues i
    | some (.inr j) => hBA.eigenvalues j
  obtain ⟨p, hp⟩ := (Polynomial.exists_eval_eq_iff node (f ∘ node)).mpr (by
    intro i j hij
    simp only [Function.comp_apply]
    rw [hij])
  have hp0 : p.eval 0 = 0 := by simpa [node, hf] using hp none
  have hleft : cfc f (A * B) = Polynomial.aeval (A * B) p := by
    calc
      cfc f (A * B) = cfc p.eval (A * B) := by
        apply hermitian_cfc_eq_of_eigenvalues (A * B) hAB
        intro i
        exact (hp (some (.inl i))).symm
      _ = Polynomial.aeval (A * B) p := cfc_polynomial p (A * B) hAB
  have hright : cfc f (B * A) = Polynomial.aeval (B * A) p := by
    calc
      cfc f (B * A) = cfc p.eval (B * A) := by
        apply hermitian_cfc_eq_of_eigenvalues (B * A) hBA
        intro j
        exact (hp (some (.inr j))).symm
      _ = Polynomial.aeval (B * A) p := cfc_polynomial p (B * A) hBA
  rw [hleft, hright]
  exact rectangular_polynomial_trace A B p hp0

/-- Nonlinear Gram trace identity, including singular matrices and unequal
dimensions. Zero eigenvalues contribute zero because f(0)=0. -/
theorem rectangular_gram_cfc_trace
    (X : Matrix ι κ ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    Matrix.trace (cfc f (X * X.transpose)) =
      Matrix.trace (cfc f (X.transpose * X)) := by
  apply rectangular_cfc_trace X X.transpose
  · simpa using Matrix.isHermitian_mul_conjTranspose_self X
  · simpa using Matrix.isHermitian_conjTranspose_mul_self X
  · exact hf

#print axioms rectangular_cfc_trace
#print axioms rectangular_gram_cfc_trace

end AiMath.Quantum
