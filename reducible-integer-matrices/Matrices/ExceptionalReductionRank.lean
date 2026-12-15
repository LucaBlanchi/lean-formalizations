module

public import Matrices.ExceptionalDiscriminant
public import Matrices.ExceptionalTraceRank

@[expose] public section

namespace Matrices

open NumberField Module Algebra Matrix

variable {K L F J : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [Fintype J] {p : ℕ}

noncomputable def exceptionalReduction (r : 𝓞 L →+* F) (σ : K →ₐ[ℚ] L) : 𝓞 K →+* F :=
  r.comp (RingOfIntegers.mapRingHom σ.toRingHom)

theorem exceptional_trace_reduction (σ : J → K →ₐ[ℚ] L) (hi : Function.Injective σ)
    (hc : Fintype.card J = finrank ℚ K) (r : 𝓞 L →+* F) (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : F) = ∑ j, exceptionalReduction r (σ j) x := by
  let E := AlgebraicClosure L
  let θ := IsScalarTower.toAlgHom ℚ L E
  let f (j : J) := θ.comp (σ j)
  have hf : Function.Injective f := by
    intro i j h
    apply hi
    ext z
    exact θ.injective (DFunLike.congr_fun h z)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by rw [AlgHom.card, hc]⟩
  have he : (Algebra.trace ℤ (𝓞 K) x : 𝓞 L) =
      ∑ j, RingOfIntegers.mapRingHom (σ j).toRingHom x := by
    apply RingOfIntegers.ext
    apply θ.injective
    change θ (algebraMap (𝓞 L) L _) = θ (algebraMap (𝓞 L) L _)
    rw [map_intCast, map_intCast, map_sum, map_sum, exceptional_trace_sum E,
      ← Equiv.sum_comp (Equiv.ofBijective f hb)]
    rfl
  rw [← map_intCast r, he, map_sum]
  rfl

theorem exceptional_reduction_card (σ : J → K →ₐ[ℚ] L) (hi : Function.Injective σ)
    (hc : Fintype.card J = finrank ℚ K) (r : 𝓞 L →+* F)
    [CharP F p] (hp : p.Prime) (hl : finrank ℚ K < p) :
    (discr K).natAbs.factorization p +
      Nat.card (Set.range (fun j => exceptionalReduction r (σ j))) = finrank ℚ K := by
  classical
  let b := RingOfIntegers.basis K
  have hh := exceptional_discr_rank b hp hl F
  have ht := exceptional_trace_rank (hc.trans_lt hl) b
    (fun j => exceptionalReduction r (σ j)) ((traceMatrix ℤ b).map (Int.castRingHom F))
    (fun i j => by
      rw [Matrix.map_apply, traceMatrix_apply, traceForm_apply]
      exact exceptional_trace_reduction σ hi hc r _)
  rw [ht] at hh
  exact hh

end Matrices
