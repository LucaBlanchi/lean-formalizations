module

public import AiMath.LittlewoodFactorDifferenceBridge
public import AiMath.LittlewoodSmallScheduleCounts
public import AiMath.LittlewoodSmallBound
public import AiMath.LittlewoodSparsePairCount
public import AiMath.LittlewoodOuterSupport

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

theorem factorDifference_outerBad_bound {d k m : ℕ}
    {a U : Fin d → Bool} {b V : Fin (k+1) → Bool}
    {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V (d+(k+1)) T rpl rph rql rqh)
    (A B : ℤ[X]) (hA : A.natDegree≤d) (hB : B.natDegree≤k+1)
    (hA0 : A.coeff 0*A.coeff 0=1) (hB0 : B.coeff 0*B.coeff 0=1)
    (hpl : c.pl=(C (A.coeff 0)*A)*(C (B.coeff 0)*B))
    (hph : c.ph=reflect d A*reflect (k+1) B)
    (hql : c.ql=(C (A.coeff 0)*A)*reflect (k+1) B)
    (hqh : c.qh=reflect d A*(C (B.coeff 0)*B)) (hm : m≤k/2) :
    (outerBad (factorDifference A B d (k+1)) (d+(k+1)) m).card ≤
      smallTargetActiveCount (endLift a U false) (endLift a U true) b V T (smallSchedule k m hm) +
        ((smallSchedule k m hm).filter (fun j => j.val∈T)).length := by
  let D := factorDifference A B d (k+1)
  have hcard : (outerBad D (d+(k+1)) m).card =
      ((smallSchedule k m hm).filter (fun j =>
        D.coeff j.val≠0 ∨ (reflect (d+(k+1)) D).coeff j.val≠0)).length := by
    simpa only [outerBad,decide_eq_true_eq] using
      (smallSchedule_filter_card k m hm (fun j =>
        decide (D.coeff j≠0 ∨ (reflect (d+(k+1)) D).coeff j≠0))).symm
  rw [hcard]
  apply filter_length_le_cover
  intro j hj hnz
  by_cases hjT : j.val∈T
  · exact Or.inr (by simpa using hjT)
  · cases hactive : smallTargetActive (endLift a U false) (endLift a U true) b V T j.val with
    | true => exact Or.inl rfl
    | false =>
      have hjm := smallSchedule_member_bound k m hm j hj
      obtain ⟨hl,hh⟩ := factorDifference_inactive_coefficients c A B hA hB hA0 hB0
        hpl hph hql hqh j.val (by omega) hjT hactive
      have hn : D.coeff j.val≠0 ∨ (reflect (d+(k+1)) D).coeff j.val≠0 := of_decide_eq_true hnz
      rcases hn with h | h
      · exact (h hl).elim
      · exact (h hh).elim

/-- The companion difference has only the unexposed middle coefficients
and the two ends of active or exceptional pairs available for its support. -/
theorem factorDifference_support_bound {d k m : ℕ}
    {a U : Fin d → Bool} {b V : Fin (k+1) → Bool}
    {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V (d+(k+1)) T rpl rph rql rqh)
    (A B : ℤ[X]) (hA : A.natDegree≤d) (hB : B.natDegree≤k+1)
    (hAd : A.coeff d=1) (hA0 : A.coeff 0*A.coeff 0=1) (hB0 : B.coeff 0*B.coeff 0=1)
    (hpl : c.pl=(C (A.coeff 0)*A)*(C (B.coeff 0)*B))
    (hph : c.ph=reflect d A*reflect (k+1) B)
    (hql : c.ql=(C (A.coeff 0)*A)*reflect (k+1) B)
    (hqh : c.qh=reflect d A*(C (B.coeff 0)*B)) (hm : m≤k/2) :
    (factorDifference A B d (k+1)).support.card ≤
      2*(smallTargetActiveCount (endLift a U false) (endLift a U true) b V T (smallSchedule k m hm) +
        ((smallSchedule k m hm).filter (fun j => j.val∈T)).length) + (d+(k+1)-2*m-1) := by
  have hmid : 2*m<d+(k+1) := by omega
  have hs := support_card_le_outer_middle (factorDifference A B d (k+1)) (d+(k+1)) m
    (factorDifference_degree A B d (k+1) hA hB) hmid
    (factorDifference_coeff_zero A B d (k+1) hAd)
    (factorDifference_coeff_top A B d (k+1) hA hB hAd hA0)
  have hb := factorDifference_outerBad_bound c A B hA hB hA0 hB0 hpl hph hql hqh hm
  exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) _)

#print axioms factorDifference_outerBad_bound
#print axioms factorDifference_support_bound
end AiMath.Littlewood
