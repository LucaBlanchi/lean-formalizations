module

public import AiMath.QuantumHammingUniformPreparation
public import AiMath.QuantumHammingPacketEmbedding
public import AiMath.QuantumHammingWordTransport

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

abbrev FixedErasedUpCap (n L m:ℕ) (hn:0<n) (c η:ℝ)
    (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ) : Prop :=
  ∃Q:BitUnitaryWord n (FullPreparationPort n L),Q.queries=L*(2*m+1) ∧
    ∀x:Cube n,L≤min (colorSet x false).card (colorSet x true).card → 
      (∀k:Fin L,|radialBeta n k.val x-βhat k|≤η) → 
      ‖Q.run x (initialPreparationPacket n L hn coeff)-
        packetHistoryEmbedding n L hn (∑t,(coeff t:ℂ) •matchingRadialPhysicalState n t.val x true)‖^2≤
        2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2))

 theorem erased_up_of_cap (n L m:ℕ) (hn:0<n) (c η:ℝ)
    (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ)
    (hsupp:∀t,L<t.val → coeff t=0) (hCap:FixedCoherentCap n L m hn c η coeff βhat) :
    FixedErasedUpCap n L m hn c η coeff βhat := by
  obtain ⟨A,hA,hAb⟩:=hCap
  obtain ⟨R,hR,hRi⟩:=packet_target_erase_word n L hn
  refine ⟨A.andThen R,?_,fun x hsite hclose=>?_⟩
  · change A.queries+R.queries=L*(2*m+1)
    omega
  · rw [←hRi coeff hsupp x,BitUnitaryWord.run_andThen_distance_sq]
    exact hAb x hsite hclose

/-- The up packet now has no which-layer target garbage. Failed histories
remain present in the unitary output. The single amplification count is
uniform in n,L,eta and the known packet/estimator parameters. -/
theorem uniform_erased_up_preparation (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∃m:ℕ,∀n L:ℕ,∀hn:0<n,∀η:ℝ,0≤η → η≤c/4 → 
      ∀coeff:Fin (n+1) → ℝ,(∑t,(coeff t)^2)=1 → (∀t,L<t.val → coeff t=0) → 
      ∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → FixedErasedUpCap n L m hn c η coeff βhat := by
  obtain ⟨m,hm⟩:=uniform_coherent_up_preparation c hc hc1
  refine ⟨m,fun n L hn η hη hηC coeff hmass hsupp βhat hhat=>?_⟩
  exact erased_up_of_cap n L m hn c η coeff βhat hsupp
    (hm n L hn η hη hηC coeff hmass βhat hhat)

#print axioms uniform_erased_up_preparation
end AiMath.Quantum.Hamming
