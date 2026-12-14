module

public import AiMath.LittlewoodCompanionBlockUniformity
public import AiMath.LittlewoodBlockSelections
public import OdlyzkoPoonen.Probability.SelectedBitWeights

@[expose] public section

set_option maxHeartbeats 1000000

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

theorem rawLiftCompanion_zero {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    (rawLiftCompanion a U b V).coeff 0=(liftPolynomial a U).coeff 0 := by
  simp only [rawLiftCompanion,mul_coeff_zero,reflected_lift_coeff_zero,mul_one]

theorem rawLiftCompanion_top {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    (rawLiftCompanion a U b V).coeff (d+e)=(liftPolynomial b V).coeff 0 := by
  have hr : (reflect e (liftPolynomial b V)).natDegree ≤ e :=
    natDegree_reflect_le.trans (by rw [liftPolynomial_natDegree,max_self])
  rw [rawLiftCompanion,coeff_mul_add_eq_of_natDegree_le (liftPolynomial_natDegree a U).le hr,
    liftPolynomial_coeff_high a U d (le_refl d),coeff_reflect,revAt_le (le_refl e),Nat.sub_self]
  simp

theorem rawCompanionParity_endpoints {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true) :
    (rawCompanionParity a b).coeff 0=1 ∧ (rawCompanionParity a b).coeff (d+e)=1 := by
  let U : Fin d → Bool := fun _ => false
  let V : Fin e → Bool := fun _ => false
  constructor
  · rw [← rawLiftCompanion_coeff_reduction a U b V 0,rawLiftCompanion_zero,
      liftPolynomial_coeff_low a U 0 hd,ha]
    change reduceFour (liftCoefficient true false)=1
    decide
  · rw [← rawLiftCompanion_coeff_reduction a U b V (d+e),rawLiftCompanion_top,
      liftPolynomial_coeff_low b V 0 he,hb]
    change reduceFour (liftCoefficient true false)=1
    decide

theorem residue_four_two_iff : ∀ z : ZMod 4,
    z=2 ↔ reduceFour z=0 ∧ upperBitFour z=true := by decide

theorem rawLiftCompanion_is_two_iff {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (j : ℕ) :
    (rawLiftCompanion a U b V).coeff j=2 ↔
      (rawCompanionParity a b).coeff j=0 ∧ upperBitFour ((rawLiftCompanion a U b V).coeff j)=true := by
  rw [residue_four_two_iff,rawLiftCompanion_coeff_reduction]

noncomputable def companionEvenCount {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool) : ℕ :=
  ((Finset.range (d+e+1)).filter (fun j => (rawCompanionParity a b).coeff j=0)).card

noncomputable def companionTwoCount {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) : ℕ :=
  ((Finset.range (d+e+1)).filter (fun j => (rawLiftCompanion a U b V).coeff j=2)).card

theorem companionEvenCount_blocks {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true) :
    companionEvenCount a b =
      (lowBlockSelection e (fun j => (rawCompanionParity a b).coeff j=0)).card +
      (highBlockSelection d e (fun j => (rawCompanionParity a b).coeff j=0)).card := by
  obtain ⟨h0,hN⟩ := rawCompanionParity_endpoints a b hd he ha hb
  unfold companionEvenCount
  apply window_count_by_blocks d e (fun j => (rawCompanionParity a b).coeff j=0)
  · rw [h0]
    exact one_ne_zero
  · rw [hN]
    exact one_ne_zero

theorem companionTwoCount_blocks {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true) :
    companionTwoCount a U b V =
      selectedTrueCount (lowBlockSelection e (fun j => (rawCompanionParity a b).coeff j=0))
        (lowCompanionBits a U b V) +
      selectedTrueCount (highBlockSelection d e (fun j => (rawCompanionParity a b).coeff j=0))
        (highCompanionBits a U b V) := by
  obtain ⟨h0,hN⟩ := rawCompanionParity_endpoints a b hd he ha hb
  have hzero : (rawLiftCompanion a U b V).coeff 0 ≠ 2 := by
    intro h
    have hz := ((rawLiftCompanion_is_two_iff a U b V 0).mp h).1
    rw [h0] at hz
    exact one_ne_zero hz
  have htop : (rawLiftCompanion a U b V).coeff (d+e) ≠ 2 := by
    intro h
    have hz := ((rawLiftCompanion_is_two_iff a U b V (d+e)).mp h).1
    rw [hN] at hz
    exact one_ne_zero hz
  have hl : lowBlockSelection e (fun j => (rawLiftCompanion a U b V).coeff j=2) =
      (lowBlockSelection e (fun j => (rawCompanionParity a b).coeff j=0)).filter
        (fun i => lowCompanionBits a U b V i=true) := by
    ext i
    simp only [lowBlockSelection,Finset.mem_filter,Finset.mem_univ,true_and,
      rawLiftCompanion_is_two_iff,lowCompanionBits]
    exact and_assoc.symm
  have hh : highBlockSelection d e (fun j => (rawLiftCompanion a U b V).coeff j=2) =
      (highBlockSelection d e (fun j => (rawCompanionParity a b).coeff j=0)).filter
        (fun i => highCompanionBits a U b V i=true) := by
    ext i
    simp only [highBlockSelection,Finset.mem_filter,Finset.mem_univ,true_and,
      rawLiftCompanion_is_two_iff,highCompanionBits_actual_coefficient]
  unfold companionTwoCount
  rw [window_count_by_blocks d e (fun j => (rawLiftCompanion a U b V).coeff j=2) hzero htop,hl,hh]
  rfl

#print axioms companionTwoCount_blocks
end AiMath.Littlewood
