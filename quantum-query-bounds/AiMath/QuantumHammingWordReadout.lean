module

public import AiMath.QuantumHammingPacketEmbedding
public import AiMath.QuantumHammingRadialReadout

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

/-- Read the actual final basis registers after the complete coherent word.
The decoder and known initial packet are fixed before the input is supplied. -/
noncomputable def packetWordReadout (n L:ℕ) (hn:0<n) (coeff:Fin (n+1) → ℝ)
    (hmass:(∑t,(coeff t)^2)=1) (Q:BitUnitaryWord n (FullPreparationPort n L)) :
    ReadoutAlgorithm n 2 (FullPreparationPort n L)
      (Fin n×ZMod 2×FullPreparationPort n L) Q.queries :=
  Q.toReadout (initialPreparationPacket n L hn coeff)
    (initialPreparationPacket_norm n L hn coeff hmass) id

 theorem packetWordReadout_finalState (n L:ℕ) (hn:0<n) (coeff:Fin (n+1) → ℝ)
    (hmass:(∑t,(coeff t)^2)=1) (Q:BitUnitaryWord n (FullPreparationPort n L)) (x:Cube n) :
    (packetWordReadout n L hn coeff hmass Q).finalState x=
      Q.run x (initialPreparationPacket n L hn coeff) :=rfl

noncomputable def packetReadoutMatching (n L:ℕ)
    (p:Fin n×ZMod 2×FullPreparationPort n L) : Matching n :=
  decodeWalkMatching n p.2.2.2.2

 theorem packetHistoryEmbedding_bad_coordinate_zero {n L:ℕ} (hn:0<n) (x:Cube n)
    (v:EuclideanSpace ℂ (RadialIndex n x)) (Good:Matching n → Prop)
    (hgood:∀r:RadialIndex n x,v.ofLp r≠0 → ∀M:Matching n,
      Colorful x M → M.val.card=r.1.val → Good M)
    (q:Fin n×ZMod 2×FullPreparationPort n L)
    (hq:¬Good (packetReadoutMatching n L q)) :
    (packetHistoryEmbedding n L hn (matchingRadialEmbedding n x v)).ofLp q=0 := by
  have hz:=radialEmbedding_bad_coordinate_zero x v Good hgood q.2.2.2.2 hq
  change (canonicalWordEmbedding hn
    (prodState (ket (idealHistory L L)) (prodState (ket (0:Fin (n+1)))
      (matchingRadialEmbedding n x v)))).ofLp q=0
  rw [canonicalWordEmbedding,taggedPhaseEmbedding_apply]
  simp [prodState_apply,hz]

/-- Ideal radial support implies an actual finite readout error bound.
The perturbed physical state need not itself have the ideal support. -/
theorem packet_readout_bad_mass_le_distance (n L:ℕ) (hn:0<n) (coeff:Fin (n+1) → ℝ)
    (hmass:(∑t,(coeff t)^2)=1) (Q:BitUnitaryWord n (FullPreparationPort n L))
    (x:Cube n) (v:EuclideanSpace ℂ (RadialIndex n x)) (Good:Matching n → Prop)
    (hgood:∀r:RadialIndex n x,v.ofLp r≠0 → ∀M:Matching n,
      Colorful x M → M.val.card=r.1.val → Good M) :
    readoutMass (packetWordReadout n L hn coeff hmass Q) x
      (fun q=>¬Good (packetReadoutMatching n L q))≤
      ‖Q.run x (initialPreparationPacket n L hn coeff)-
        packetHistoryEmbedding n L hn (matchingRadialEmbedding n x v)‖^2 := by
  unfold readoutMass
  rw [packetWordReadout_finalState]
  change (∑q,if ¬Good (packetReadoutMatching n L q) then
    Complex.normSq ((Q.run x (initialPreparationPacket n L hn coeff)).ofLp q) else 0)≤_
  exact bad_basis_mass_le_distance_sq _ _ _
    (fun q hq=>packetHistoryEmbedding_bad_coordinate_zero hn x v Good hgood q hq)

#print axioms packet_readout_bad_mass_le_distance
end AiMath.Quantum.Hamming
