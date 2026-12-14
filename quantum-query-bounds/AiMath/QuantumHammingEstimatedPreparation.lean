module

public import AiMath.QuantumHammingErasedPreparation
public import AiMath.QuantumHammingEstimatedCoinWord

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

abbrev FixedEstimatedPacketCap (n L m:ℕ) (hn:0<n) (c η bhat:ℝ)
    (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ) : Prop :=
  ∃Q:BitUnitaryWord n (FullPreparationPort n L),Q.queries=L*(2*m+1) ∧
    ∀x:Cube n,L≤min (colorSet x false).card (colorSet x true).card → 
      (∀k:Fin L,|radialBeta n k.val x-βhat k|≤η) → 
      ‖Q.run x (initialPreparationPacket n L hn coeff)-
        packetHistoryEmbedding n L hn (estimatedChiPacket n bhat coeff x)‖^2≤
        2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2))

 theorem estimated_packet_of_cap (n L m:ℕ) (hn:0<n) (c η bhat:ℝ)
    (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ)
    (hdom:∀t,coeff t≠0 → 0<(n:ℝ)-2*t.val ∧|bhat|<(n:ℝ)-2*t.val)
    (hCap:FixedErasedUpCap n L m hn c η coeff βhat) :
    FixedEstimatedPacketCap n L m hn c η bhat coeff βhat := by
  obtain ⟨A,hA,hAb⟩:=hCap
  obtain ⟨R,hR,hRi⟩:=estimated_coin_packet_word n L hn bhat
  refine ⟨A.andThen R,?_,fun x hsite hclose=>?_⟩
  · change A.queries+R.queries=L*(2*m+1)
    omega
  · rw [←hRi coeff hdom x,BitUnitaryWord.run_andThen_distance_sq]
    exact hAb x hsite hclose

/-- A single actual preparation word creates the coherent packet with the
known estimated coin, with target erased and all failure flags retained.
The amplification count is uniform in all size and estimator parameters. -/
theorem uniform_estimated_packet_preparation (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∃m:ℕ,∀n L:ℕ,∀hn:0<n,∀η:ℝ,0≤η → η≤c/4 → 
      ∀coeff:Fin (n+1) → ℝ,(∑t,(coeff t)^2)=1 → (∀t,L<t.val → coeff t=0) → 
      ∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → ∀bhat:ℝ,
      (∀t,coeff t≠0 → 0<(n:ℝ)-2*t.val ∧|bhat|<(n:ℝ)-2*t.val) → 
      FixedEstimatedPacketCap n L m hn c η bhat coeff βhat := by
  obtain ⟨m,hm⟩:=uniform_erased_up_preparation c hc hc1
  refine ⟨m,fun n L hn η hη hηC coeff hmass hsupp βhat hhat bhat hdom=>?_⟩
  exact estimated_packet_of_cap n L m hn c η bhat coeff βhat hdom
    (hm n L hn η hη hηC coeff hmass hsupp βhat hhat)

#print axioms uniform_estimated_packet_preparation
end AiMath.Quantum.Hamming
