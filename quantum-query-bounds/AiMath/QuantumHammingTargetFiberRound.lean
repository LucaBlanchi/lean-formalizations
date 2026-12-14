module

public import AiMath.QuantumHammingFlaggedStep
public import AiMath.QuantumHammingWordIdle

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- One complete coherent target-controlled round. An active target grows
from k to k+1; a completed target is exactly unchanged. Both branches use
one fixed cap and set passing ancilla/flag labels to the same known values.
The round is indexed from zero, hence active means k<target. -/
theorem preparation_target_round_fiber_exists (n:ℕ) (hn:0<n) (c η:ℝ)
    (hc:0<c) (hc1:c≤1) (hη:0≤η) (hηC:η≤c/4) :
    ∃m:ℕ,∀βhat:ℝ,c≤βhat→∀k:ℕ,
      ∃P:BitUnitaryWord n (Fin (n+1)×(Bool×PreparationPort n)),P.queries=2*m+1 ∧
        ∀x (t:Fin (n+1))
        (hj:k<t.val→k<min (colorSet x false).card (colorSet x true).card)
        (hclose:k<t.val→|radialBeta n k x-βhat|≤η),
        ∃z:EuclideanSpace ℂ (Bool×PreparationPort n),∃amp:ℝ,
          P.run x (canonicalWordEmbedding hn (prodState (ket t)
            (prodState (ket false) (preparationRadialState n (min t.val k) x false true))))=
            canonicalWordEmbedding hn (prodState (ket t) z) ∧
          condState true z=
            (amp:ℂ) •preparationRadialState n (min t.val (k+1)) x true true ∧
          0<amp ∧amp≤1 ∧1-amp≤(Real.pi^2/(2*c^2))*η^2 := by
  obtain ⟨m,hm⟩:=matched_flagged_step_exists n hn c η hc hc1 hη hηC
  refine ⟨m,fun βhat hhat k=>?_⟩
  obtain ⟨A,hA,hAr⟩:=hm βhat hhat
  obtain ⟨I,hI,hIr⟩:=inactive_preparation_word_exists n hn (2*m+1)
  let F:Fin (n+1)→BitUnitaryWord n (Bool×PreparationPort n):=
    fun t=>if k<t.val then A else I
  have hF:∀t,(F t).queries=2*m+1 :=by
    intro t
    dsimp [F]
    split_ifs <;>assumption
  refine ⟨BitUnitaryWord.family F (2*m+1),rfl,fun x t hj hclose=>?_⟩
  by_cases ht:k<t.val
  · have hmin:min t.val k=k:=Nat.min_eq_right ht.le
    have hnext:min t.val (k+1)=k+1:=Nat.min_eq_right ht
    obtain ⟨z,amp,hAz,hpass,hamp⟩:=hAr x k (hj ht) (hclose ht)
    refine ⟨z,amp,?_,?_,hamp⟩
    · rw [hmin,←wordFamily_canonicalEncoding,BitUnitaryWord.run_family F _ hF]
      rw [show F t=A by simp [F,ht]]
      change wordFamilyState t (A.run x (canonicalWordEmbedding hn
        (prodState (ket false) (preparationRadialState n k x false true))))=_
      rw [hAz,wordFamily_canonicalEncoding]
    · rw [hnext]
      exact hpass
  · have hmin:min t.val k=t.val:=Nat.min_eq_left (Nat.le_of_not_gt ht)
    have hnext:min t.val (k+1)=t.val:=Nat.min_eq_left (by omega)
    let v:=preparationRadialState n t.val x true true
    refine ⟨prodState (ket true) v,1,?_,?_,by norm_num,le_refl _,?_⟩
    · rw [hmin,←wordFamily_canonicalEncoding,BitUnitaryWord.run_family F _ hF]
      rw [show F t=I by simp [F,ht]]
      change wordFamilyState t (I.run x (canonicalWordEmbedding hn
        (prodState (ket false) (prodState (ket false) (matchingRadialPhysicalState n t.val x true)))))=_
      rw [hIr,wordFamily_canonicalEncoding]
      rfl
    · simp [hnext,v,condState_prodState,ket_apply]
    · simp only [sub_self]
      positivity

#print axioms preparation_target_round_fiber_exists
end AiMath.Quantum.Hamming
