module

public import AiMath.QuantumHammingTargetFiberRound
public import AiMath.QuantumHammingHistoryAction

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

noncomputable def historyRadialBasis (n L:ℕ) (hn:0<n) (k:ℕ) (x:Cube n) (t:Fin (n+1)) :
    ValueState (Fin n) (ZMod 2) (FullPreparationPort n L) :=
  canonicalWordEmbedding hn (prodState (ket (idealHistory L k))
    (prodState (ket t) (matchingRadialPhysicalState n (min t.val k) x true)))

/-- A fixed family of executable physical rounds. Every estimate produces
unitary words with the same cap; closeness of the estimate is used only to
bound the positive accepted amplitudes. Both the no-reentry property and
the ideal-state action are derived from the actual words. -/
theorem preparation_history_rounds_exists (n L:ℕ) (hn:0<n) (c η:ℝ)
    (hc:0<c) (hc1:c≤1) (hη:0≤η) (hηC:η≤c/4) :
    ∃m:ℕ,∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → 
      ∃G:Fin L → BitUnitaryWord n (FullPreparationPort n L),
        (∀k,(G k).queries=2*m+1) ∧
        (∀x k v,predProj (physicalHistoryPredicate n L (k.val+1)) ((G k).operator x v)=
          predProj (physicalHistoryPredicate n L (k.val+1))
            ((G k).operator x (predProj (physicalHistoryPredicate n L k.val) v))) ∧
        ∀x:Cube n,L≤min (colorSet x false).card (colorSet x true).card → 
          (∀k:Fin L,|radialBeta n k.val x-βhat k|≤η) → 
          ∃a:Fin L → Fin (n+1) → ℝ,
            (∀k t,0<a k t ∧a k t≤1 ∧1-a k t≤(Real.pi^2/(2*c^2))*η^2) ∧
            ∀k t,predProj (physicalHistoryPredicate n L (k.val+1))
              ((G k).operator x (historyRadialBasis n L hn k.val x t))=
              (a k t:ℂ) •historyRadialBasis n L hn (k.val+1) x t := by
  obtain ⟨m,hm⟩:=preparation_target_round_fiber_exists n hn c η hc hc1 hη hηC
  refine ⟨m,fun βhat hhat=>?_⟩
  choose Q hQ hQr using (fun k:Fin L=>hm (βhat k) (hhat k) k.val)
  let G:Fin L → BitUnitaryWord n (FullPreparationPort n L):=fun k=>historyRoundWord n L k (Q k)
  refine ⟨G,fun k=>hQ k,?_,fun x hsite hclose=>?_⟩
  · intro x k v
    exact historyRoundWord_no_reentry n L k (Q k) x v
  · have hlocal (k:Fin L) (t:Fin (n+1)) :=
      hQr k x t (fun _=>lt_of_lt_of_le k.isLt hsite) (fun _=>hclose k)
    choose z a hrun hpass hamp using hlocal
    refine ⟨a,hamp,fun k t=>?_⟩
    have he:=historyRoundWord_action n L hn k (Q k) x t
      (matchingRadialPhysicalState n (min t.val k.val) x true)
      (matchingRadialPhysicalState n (min t.val (k.val+1)) x true)
      (z k t) (a k t:ℂ) (hrun k t) (hpass k t)
    simpa only [historyRadialBasis,BitUnitaryWord.operator_apply] using he

#print axioms preparation_history_rounds_exists
end AiMath.Quantum.Hamming
