module

public import Matrices.ExceptionalReductionRank
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Matrices

open NumberField Module Algebra Matrix

variable {L F : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    [Field F] {p : ℕ} [CharP F p]

/-- In a normal extension ramification in the discriminant forces two
automorphisms to induce the same residue map. No tameness is needed. -/
theorem exceptional_inertia_collision (r : 𝓞 L →+* F) (hp : (p:ℤ) ∣ discr L) :
    ¬ Function.Injective (fun g : Gal(L/ℚ) => exceptionalReduction r g.toAlgHom) := by
  classical
  intro hi
  have hc : Fintype.card Gal(L/ℚ) = finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let b₀ := RingOfIntegers.basis L
  let e := Fintype.equivOfCardEq (α := Free.ChooseBasisIndex ℤ (𝓞 L)) (β := Gal(L/ℚ))
    (by rw [← finrank_eq_card_basis b₀, RingOfIntegers.rank, hc])
  let b := b₀.reindex e
  let ρ := fun g : Gal(L/ℚ) => exceptionalReduction r g.toAlgHom
  let B : Matrix Gal(L/ℚ) Gal(L/ℚ) F := Matrix.of fun g i => ρ g (b i)
  have he : (Int.castRingHom F).mapMatrix (traceMatrix ℤ b) = B.transpose * B := by
    ext i j
    rw [Matrix.mul_apply]
    have hu := exceptional_trace_reduction (fun g : Gal(L/ℚ) => g.toAlgHom)
      (by intro g h he; ext x; exact DFunLike.congr_fun he x) hc r (b i * b j)
    simp only [map_mul] at hu
    exact hu
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp (exceptional_embedding_independent b ρ hi))
  have hh := congrArg Matrix.det he
  rw [← RingHom.map_det, ← Algebra.discr_def, NumberField.discr_eq_discr L b, det_mul,
    det_transpose] at hh
  have hz : (Int.castRingHom F) (discr L) = 0 := (CharP.intCast_eq_zero_iff F p _).mpr hp
  exact mul_ne_zero hd.ne_zero hd.ne_zero (hh.symm.trans hz)

theorem exceptional_inertia_element (r : 𝓞 L →+* F) (hp : (p:ℤ) ∣ discr L) :
    ∃ g : Gal(L/ℚ), g ≠ 1 ∧ ∀ z : 𝓞 L, exceptionalReduction r g.toAlgHom z = r z := by
  have hh := exceptional_inertia_collision r hp
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨g,h,he,hn⟩ := hh
  refine ⟨g*h⁻¹, fun hgh => hn (mul_inv_eq_one.mp hgh), fun z => ?_⟩
  let u := RingOfIntegers.mapRingHom (h⁻¹).toAlgHom.toRingHom z
  have hz : RingOfIntegers.mapRingHom h.toAlgHom.toRingHom u = z := by
    apply RingOfIntegers.ext
    change h (h.symm (z:L)) = _
    exact h.apply_symm_apply _
  change exceptionalReduction r g.toAlgHom u = _
  rw [he]
  exact congrArg r hz

end Matrices
