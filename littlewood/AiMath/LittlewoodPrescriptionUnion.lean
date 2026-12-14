module

public import AiMath.LittlewoodPrescriptionEntropy
public import AiMath.LittlewoodDenseScheduleCounts
public import AiMath.LittlewoodDenseBound
public import AiMath.LittlewoodSmallBound
public import OdlyzkoPoonen.Probability.FiniteBounds

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- Union over the entire bounded prescription space on the original
sample space. The indexing is fixed before sampling any factor lifts. -/
theorem window_union_probability_bound {Ω : Type*} [Fintype Ω]
    (N s : ℕ) (E : WindowPrescription N → Ω → Prop) (p : ℝ)
    (h : ∀ w, (windowExceptionSet w).card≤s → uniformProbability (E w)≤p) :
    uniformProbability (fun ω => ∃ w, (windowExceptionSet w).card≤s ∧ E w ω) ≤
      (Nat.card {w : WindowPrescription N // (windowExceptionSet w).card≤s}:ℝ)*p := by
  let W := {w : WindowPrescription N // (windowExceptionSet w).card≤s}
  calc
    _ ≤ uniformProbability (fun ω => ∃ w : W, E w.val ω) := by
      apply uniformProbability_mono
      rintro ω ⟨w,hw,he⟩
      exact ⟨⟨w,hw⟩,he⟩
    _ ≤ ∑ w : W, uniformProbability (E w.val) := uniformProbability_exists_le_sum _
    _ ≤ ∑ _w : W, p := Finset.sum_le_sum (fun w _ => h w.val w.property)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,W]

/-- Dense-factor bound after union over every compatible finite prescription,
with the exception count deducted explicitly from the reveal schedule. -/
theorem dense_window_union_probability (n k m s : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (a : Fin (n+1) → Bool) (b : Fin (k+1) → Bool)
    (ha : a 0=true) (hb : b 0=true) :
    uniformProbability (fun p : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) =>
      ∃ w : WindowPrescription (n+k+2), (windowExceptionSet w).card≤s ∧
        Nonempty (CompatibleProducts a p.1 b p.2 (n+k+2) (windowExceptionSet w)
          (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3))) ≤
      (Nat.card {w : WindowPrescription (n+k+2) // (windowExceptionSet w).card≤s}:ℝ)*
        (3/4:ℝ)^(m-s) := by
  apply window_union_probability_bound
  intro w hw
  apply (dense_compatible_probability n k m hn hk a b ha hb (windowExceptionSet w)
    (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)).trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (denseSchedule_good_count n k m hn hk (windowExceptionSet w) s hw)

/-- High-activity small-factor bound after union over all prescriptions. -/
theorem small_window_union_probability (d k m s r : ℕ) (hd : 0<d) (hm : m≤k/2)
    (a : Fin d → Bool) (b : Fin (k+1) → Bool)
    (ha : a ⟨0,hd⟩=true) (hb : b 0=true) :
    uniformProbability (fun p : (Fin d → Bool) × (Fin (k+1) → Bool) =>
      ∃ w : WindowPrescription (d+k+1), (windowExceptionSet w).card≤s ∧
        (Nonempty (CompatibleProducts a p.1 b p.2 (d+k+1) (windowExceptionSet w)
          (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)) ∧
        r≤smallTargetActiveCount (endLift a p.1 false) (endLift a p.1 true)
          b p.2 (windowExceptionSet w) (smallSchedule k m hm))) ≤
      (Nat.card {w : WindowPrescription (d+k+1) // (windowExceptionSet w).card≤s}:ℝ)*
        (1/2:ℝ)^r := by
  apply window_union_probability_bound
  intro w _hw
  exact small_compatible_probability d k m hd hm a b ha hb (windowExceptionSet w)
    (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3) r

#print axioms dense_window_union_probability
#print axioms small_window_union_probability
end AiMath.Littlewood
