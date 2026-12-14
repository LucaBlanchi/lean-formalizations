module

public import AiMath.LittlewoodPolynomialMagnitudeEncoding
public import AiMath.LittlewoodSparseProbability

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

abbrev ExactNormSparsePolynomial (N s : ℕ) := {D : ℤ[X] //
  D.natDegree≤N ∧ (∑ j ∈ D.support,D.coeff j^2)≤4*(N+1:ℤ) ∧ D.support.card=s}

noncomputable instance exactNormSparsePolynomialFintype (N s : ℕ) :
    Fintype (ExactNormSparsePolynomial N s) :=
  Fintype.ofInjective
    (fun D => (⟨D.val,D.property.1,D.property.2.1,D.property.2.2.le⟩ : NormSparsePolynomial N s))
    (by
      intro D E h
      apply Subtype.ext
      exact congrArg (fun x : NormSparsePolynomial N s => x.val) h)

theorem exact_norm_sparse_polynomial_count (N s : ℕ) :
    Nat.card (ExactNormSparsePolynomial N s) ≤
      (N+1).choose s*2^s*(Nat.floor (2*Real.sqrt ((N+1:ℝ)*s))).choose s := by
  let M := Nat.floor (2*Real.sqrt ((N+1:ℝ)*s))
  let f : ExactNormSparsePolynomial N s → MagnitudeBoundedPolynomial N s M :=
    fun D => ⟨D.val,D.property.1,D.property.2.2,
      sparse_natAbs_magnitude_floor D.val N s D.property.2.1 D.property.2.2.le⟩
  have hf : Function.Injective f := by
    intro D E h
    apply Subtype.ext
    exact congrArg (fun x : MagnitudeBoundedPolynomial N s M => x.val) h
  let g := encodeMagnitudeBoundedPolynomial N s M ∘ f
  have hg : Function.Injective g := (encodeMagnitudeBoundedPolynomial_injective N s M).comp hf
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective g hg).trans
    (support_magnitude_data_card_le (N+1) s M)

/-- The literal support/sign/magnitude binomial sum in Lemma 2.1. The zero
polynomial is excluded, and all positive support sizes through S are counted. -/
theorem nonzero_norm_sparse_polynomial_count (N S : ℕ) :
    Nat.card (NonzeroNormSparsePolynomial N S) ≤
      ∑ k : Fin S,(N+1).choose (k.val+1)*2^(k.val+1)*
        (Nat.floor (2*Real.sqrt ((N+1:ℝ)*(k.val+1)))).choose (k.val+1) := by
  let f : NonzeroNormSparsePolynomial N S → Σ k : Fin S,ExactNormSparsePolynomial N (k.val+1) :=
    fun D =>
      have hpos : 0<D.val.val.support.card := by
        apply Finset.card_pos.mpr
        by_contra hn
        have hz : D.val.val.support=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        exact D.property (Polynomial.support_eq_empty.mp hz)
      ⟨⟨D.val.val.support.card-1,by have := D.val.property.2.2; omega⟩,
        ⟨D.val.val,D.val.property.1,D.val.property.2.1,by
          change D.val.val.support.card=D.val.val.support.card-1+1
          omega⟩⟩
  have hf : Function.Injective f := by
    intro D E h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun c : Σ k : Fin S,ExactNormSparsePolynomial N (k.val+1) => c.2.val) h
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (Σ k : Fin S,ExactNormSparsePolynomial N (k.val+1)) :=
      Fintype.card_le_of_injective f hf
    _ = ∑ k : Fin S,Nat.card (ExactNormSparsePolynomial N (k.val+1)) := by
      simp only [Fintype.card_sigma,Nat.card_eq_fintype_card]
    _ ≤ _ := Finset.sum_le_sum (fun k _ => by
      simpa only [Nat.cast_add,Nat.cast_one] using exact_norm_sparse_polynomial_count N (k.val+1))

#print axioms exact_norm_sparse_polynomial_count
#print axioms nonzero_norm_sparse_polynomial_count
end AiMath.Littlewood
