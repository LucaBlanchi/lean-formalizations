module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

open NumberField
namespace Matrices

/-- An arithmetic Frobenius and simultaneous reduction on all algebraic integers. -/
theorem exists_integral_frobenius (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] :
    ∃ (ρ : 𝓞 K →+* AlgebraicClosure (ZMod p)) (g : Gal(K/ℚ)), ∀ x, ρ (g • x) = ρ x ^ p := by
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(p : ℤ)}) (fun x ↦ by simp +contextual)
  have he : Q.under ℤ = Ideal.span {(p : ℤ)} := e
  have hp : (p : 𝓞 K) ∈ Q := by
    have h : (p : ℤ) ∈ Q.under ℤ := he ▸ Ideal.subset_span (by simp)
    simpa [Ideal.mem_under] using h
  have hn : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp
  have : Ring.HasFiniteQuotients (𝓞 K) := .of_module_finite ℤ _
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hn
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  let : CharP (𝓞 K ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  let : Algebra (ZMod p) (𝓞 K ⧸ Q) := ZMod.algebra _ _
  let f : (𝓞 K ⧸ Q) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), g, fun x => ?_⟩
  have h : Ideal.Quotient.mk Q (g • x) = Ideal.Quotient.mk Q (x ^ Nat.card (ℤ ⧸ Q.under ℤ)) :=
    Ideal.Quotient.eq.mpr (hg x)
  rw [he, Int.card_ideal_quot, map_pow] at h
  rw [RingHom.comp_apply, h, map_pow]
  rfl
end Matrices
