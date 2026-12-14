module

public import AiMath.LittlewoodIntegralWindowCover
public import AiMath.LittlewoodPrescriptionUnion

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The dense branch now starts with all actual integer sign factorizations,
not with a prescribed exposure or compatibility hypothesis. -/
theorem dense_integral_factorization_probability (n k m s : ℕ)
    (hn : m≤n/2) (hk : m≤k/2)
    (a : Fin (n+1) → Bool) (b : Fin (k+1) → Bool)
    (ha : a 0=true) (hb : b 0=true)
    (hE : 9*companionEvenCount a b≤4*s) :
    uniformProbability (fun p : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) =>
      HasSignFactorizationAbove a p.1 b p.2) ≤
      (Nat.card {w : WindowPrescription (n+k+2) // (windowExceptionSet w).card≤s}:ℝ)*
        (3/4:ℝ)^(m-s) := by
  apply le_trans (uniformProbability_mono (fun p hp => ?_))
    (dense_window_union_probability n k m s hn hk a b ha hb)
  obtain ⟨A,B,hA,hB,hd,he,hmA,hmB,v,hAB⟩ := hp
  have hw := integral_factor_window_coverage a p.1 b p.2 A B hA hB hd he hmA hmB v hAB
  have hN : (n+1)+(k+1)=n+k+2 := by omega
  rw [hN] at hw
  obtain ⟨w,hcard,hcomp⟩ := hw
  exact ⟨w,by omega,hcomp⟩

#print axioms dense_integral_factorization_probability
end AiMath.Littlewood
