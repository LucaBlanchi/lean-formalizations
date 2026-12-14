module

public import AiMath.QuantumHammingEstimatedPreparation
public import AiMath.QuantumHammingPacketWalkWord

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

abbrev FixedPreparedWalkCap (n L m T:ℕ) (hn:0<n) (c η bhat:ℝ)
    (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ) : Prop :=
  ∃Q:BitUnitaryWord n (FullPreparationPort n L),Q.queries=L*(2*m+1)+T ∧
    ∀x:Cube n,L≤min (colorSet x false).card (colorSet x true).card → 
      (∀k:Fin L,|radialBeta n k.val x-βhat k|≤η) → 
      ‖Q.run x (initialPreparationPacket n L hn coeff)-
        packetHistoryEmbedding n L hn ((matchingRealWalk n x)^[T]
          (estimatedChiPacket n bhat coeff x))‖^2≤
        2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2))

 theorem prepared_walk_of_cap (n L m T:ℕ) (hn:0<n) (c η bhat:ℝ)
    (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ)
    (hCap:FixedEstimatedPacketCap n L m hn c η bhat coeff βhat) :
    FixedPreparedWalkCap n L m T hn c η bhat coeff βhat := by
  obtain ⟨A,hA,hAb⟩:=hCap
  obtain ⟨R,hR,hRi⟩:=packetRealWalk_word_exists n L hn T
  refine ⟨A.andThen R,?_,fun x hsite hclose=>?_⟩
  · change A.queries+R.queries=L*(2*m+1)+T
    omega
  · rw [←hRi x (estimatedChiPacket n bhat coeff x),BitUnitaryWord.run_andThen_distance_sq]
    exact hAb x hsite hclose

/-- The actual walk is always executed after preparation, including on
failed histories. There is no intermediate measurement or packet reset.
Its T oracle calls are counted once, preserving the leading walk budget. -/
theorem uniform_prepared_walk (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∃m:ℕ,∀n L:ℕ,∀hn:0<n,∀η:ℝ,0≤η → η≤c/4 → 
      ∀coeff:Fin (n+1) → ℝ,(∑t,(coeff t)^2)=1 → (∀t,L<t.val → coeff t=0) → 
      ∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → ∀bhat:ℝ,
      (∀t,coeff t≠0 → 0<(n:ℝ)-2*t.val ∧|bhat|<(n:ℝ)-2*t.val) → 
      ∀T:ℕ,FixedPreparedWalkCap n L m T hn c η bhat coeff βhat := by
  obtain ⟨m,hm⟩:=uniform_estimated_packet_preparation c hc hc1
  refine ⟨m,fun n L hn η hη hηC coeff hmass hsupp βhat hhat bhat hdom T=>?_⟩
  exact prepared_walk_of_cap n L m T hn c η bhat coeff βhat
    (hm n L hn η hη hηC coeff hmass hsupp βhat hhat bhat hdom)

#print axioms uniform_prepared_walk
end AiMath.Quantum.Hamming
