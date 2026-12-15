module

public import Matrices.IntegralConjugation

@[expose] public section


namespace Matrices

theorem conjugate_encoding_injective {n : ℕ} {I : Type*}
    (A : I → Matrix (Fin n) (Fin n) ℤ) (hA : Function.Injective A)
    (γ : I → Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Function.Injective (fun i => (γ i, ((γ i)⁻¹).val * A i * (γ i).val)) := by
  intro i j he
  have hg : γ i = γ j := congrArg Prod.fst he
  have hm := congrArg Prod.snd he
  apply hA
  apply (integralConjugation ((γ j)⁻¹)).injective
  simpa [integralConjugation, hg] using hm
end Matrices
