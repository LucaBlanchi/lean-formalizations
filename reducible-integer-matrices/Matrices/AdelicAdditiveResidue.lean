module

public import Matrices.AdelicAdditiveModulus

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def additiveSmall (v : HeightOneSpectrum (𝓞 K)) : Set (AdeleRing (𝓞 K) K) :=
  {x | Valued.v (x.2 v) < 1}

theorem additiveSmall_open (v : HeightOneSpectrum (𝓞 K)) : IsOpen (additiveSmall v) := by
  have h : IsOpen {x : v.adicCompletion K | Valued.v x < 1} := by
    simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball (v.adicCompletion K) 1
  have hc : Continuous (fun x : AdeleRing (𝓞 K) K => x.2 v) :=
    (RestrictedProduct.continuous_eval v).comp continuous_snd
  exact h.preimage hc

def additiveTranslate (a : 𝓞 K) : AdeleRing (𝓞 K) K :=
  (0,algebraMap K (FiniteAdeleRing (𝓞 K) K) (a:K))

theorem additiveTranslate_separate (v : HeightOneSpectrum (𝓞 K)) (a b : 𝓞 K)
    (x : AdeleRing (𝓞 K) K) (ha : x + additiveTranslate a ∈ additiveSmall v)
    (hb : x + additiveTranslate b ∈ additiveSmall v) :
    Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq,← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K),
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have ht := (Valued.v.map_sub ((x + additiveTranslate a).2 v)
    ((x + additiveTranslate b).2 v)).trans_lt (max_lt ha hb)
  change Valued.v ((x.2 v + algebraMap K (v.adicCompletion K) (a : K)) -
    (x.2 v + algebraMap K (v.adicCompletion K) (b : K))) < 1 at ht
  rw [add_sub_add_left_eq_sub,← map_sub] at ht
  exact ht

theorem additiveTranslate_cell (z x : AdeleRing (𝓞 K) K) (a : 𝓞 K)
    (h : x + additiveTranslate a + z ∈ additiveAdeleCell (𝓞 K) K) :
    x + z ∈ additiveAdeleCell (𝓞 K) K := by
  rw [add_right_comm] at h
  have hh : (additiveTranslate a).2 ∈ (additiveIntegralMap (𝓞 K) K).range :=
    (additive_diagonal_integral (R:=𝓞 K) (a : K)).mpr ⟨a,rfl⟩
  have h₁ : (x+z).1 + 0 ∈ additiveInfinityCell K := h.1
  have h₂ : (x+z).2 + (additiveTranslate a).2 ∈ (additiveIntegralMap (𝓞 K) K).range := h.2
  exact ⟨by rwa [add_zero] at h₁,by simpa using (additiveIntegralMap (𝓞 K) K).range.sub_mem h₂ hh⟩

end
end Matrices
