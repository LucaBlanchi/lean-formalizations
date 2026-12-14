module

public import AiMath.QuantumHammingCoherentPreparation
public import AiMath.QuantumHammingTargetErasure

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Fin.NatCast
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

noncomputable def productKetEmbedding {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (i:ι) : EuclideanSpace ℂ κ→ₗᵢ[ℂ]EuclideanSpace ℂ (ι×κ) where
  toFun v:=prodState (ket i) v
  map_add' v w:=prodState_add_right _ v w
  map_smul' c v:=prodState_smul_right c _ v
  norm_map' v:=by
    change ‖prodState (ket i) v‖=‖v‖
    rw [norm_prodState,norm_ket,one_mul]

/-- A fixed isometric embedding of the data into the all-pass history,
with the target erased to zero. This embedding is independent of x. -/
noncomputable def packetHistoryEmbedding (n L:ℕ) (hn:0<n) :
    EuclideanSpace ℂ (MatchingWalkPort n)→ₗᵢ[ℂ]
      ValueState (Fin n) (ZMod 2) (FullPreparationPort n L) :=
  (canonicalWordEmbedding hn).comp
    ((productKetEmbedding (idealHistory L L)).comp (productKetEmbedding (0:Fin (n+1))))

noncomputable def finTargetErase (n:ℕ) :
    EuclideanSpace ℂ (Fin (n+1)×MatchingWalkPort n)≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n+1)×MatchingWalkPort n) :=
  targetEraseUnitary (n+1) (fun p:MatchingWalkPort n=>(upPortLayer p:ZMod (n+1)))

 theorem finTargetErase_radial (n:ℕ) (x:Cube n) (t:Fin (n+1)) :
    finTargetErase n (prodState (ket t) (matchingRadialPhysicalState n t.val x true))=
      prodState (ket 0) (matchingRadialPhysicalState n t.val x true) := by
  letI : NeZero (n+1):=t.neZero
  have he:=radial_up_target_erasure n t.val x
  change finTargetErase n (prodState (ket (Nat.cast t.val:Fin (n+1)))
    (matchingRadialPhysicalState n t.val x true))=_ at he
  simp only [Fin.cast_val_eq_self] at he
  exact he

noncomputable def fullTargetErase (n L:ℕ) :
    EuclideanSpace ℂ (FullPreparationPort n L)≃ₗᵢ[ℂ]EuclideanSpace ℂ (FullPreparationPort n L) :=
  ctrlUnitary (fun _:PreparationHistory L=>finTargetErase n)

 theorem fullTargetErase_radial (n L:ℕ) (x:Cube n) (t:Fin (n+1)) (ht:t.val≤L) :
    fullTargetErase n L (prodState (ket (idealHistory L L))
      (prodState (ket t) (matchingRadialPhysicalState n (min t.val L) x true)))=
      prodState (ket (idealHistory L L)) (prodState (ket 0) (matchingRadialPhysicalState n t.val x true)) := by
  rw [fullTargetErase,ctrlUnitary_prodState_ket,Nat.min_eq_left ht]
  rw [finTargetErase_radial]

/-- The target label is erased coherently. The actual free word is unitary
also on failed histories, where its reversible output may remain garbage. -/
theorem packet_target_erase_word (n L:ℕ) (hn:0<n) :
    ∃R:BitUnitaryWord n (FullPreparationPort n L),R.queries=0 ∧
      ∀coeff:Fin (n+1)→ℝ,(∀t,L<t.val→coeff t=0)→∀x:Cube n,
        R.operator x (∑t,(coeff t:ℂ) •historyRadialBasis n L hn L x t)=
          packetHistoryEmbedding n L hn (∑t,(coeff t:ℂ) •matchingRadialPhysicalState n t.val x true) := by
  obtain ⟨R,hR,hRr⟩:=canonical_free_word_exists hn (fullTargetErase n L)
  refine ⟨R,hR,fun coeff hsupp x=>?_⟩
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht:t.val≤L
  · rw [BitUnitaryWord.operator_apply]
    change (coeff t:ℂ) •R.run x (canonicalWordEmbedding hn _)=_
    rw [hRr,fullTargetErase_radial n L x t ht]
    rfl
  · rw [hsupp t (by omega)]
    simp

#print axioms packet_target_erase_word
end AiMath.Quantum.Hamming
