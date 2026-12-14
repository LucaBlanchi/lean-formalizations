module

public import AiMath.QuantumHammingPreparationRounds
public import AiMath.QuantumHammingPreparationSeed
public import AiMath.QuantumHammingCoherentFlags

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem historyRadialBasis_orthonormal (n L:ℕ) (hn:0<n) (k:ℕ) (x:Cube n)
    (hk:k≤min (colorSet x false).card (colorSet x true).card) :
    Orthonormal ℂ (historyRadialBasis n L hn k x) := by
  constructor
  · intro t
    simp only [historyRadialBasis,(canonicalWordEmbedding hn).norm_map,norm_prodState,norm_ket,one_mul]
    exact matchingRadialPhysicalState_norm n (min t.val k) x true
      ((Nat.min_le_right _ _).trans hk)
  · intro i j hij
    simp only [historyRadialBasis,(canonicalWordEmbedding hn).inner_map_map,inner_prodState]
    have he:inner ℂ (ket i) (ket j)=0 := by
      rw [ket,EuclideanSpace.inner_single_left]
      simp [ket_apply,hij]
    rw [he,zero_mul,mul_zero]

 theorem historyRadialBasis_pass (n L:ℕ) (hn:0<n) (k:ℕ) (x:Cube n) (t:Fin (n+1)) :
    predProj (physicalHistoryPredicate n L k) (historyRadialBasis n L hn k x t)=
      historyRadialBasis n L hn k x t := by
  change predProj (fun q:Fin n×ZMod 2×FullPreparationPort n L=>historyPass L k q.2.2.1)
    (canonicalWordEmbedding hn _)=_
  rw [canonical_predProj hn (fun p:FullPreparationPort n L=>historyPass L k p.1)]
  apply congrArg (canonicalWordEmbedding hn)
  ext q
  rw [predProj_apply]
  by_cases hq:q.1=idealHistory L k
  · simp [hq,historyPass_ideal]
  · simp [prodState_apply,ket_apply,hq]

/-- The initial packet is a specified vector using the all-zero reference
input only. Its value is therefore known before the actual oracle input. -/
noncomputable def initialPreparationPacket (n L:ℕ) (hn:0<n) (coeff:Fin (n+1) → ℝ) :
    ValueState (Fin n) (ZMod 2) (FullPreparationPort n L) :=
  ∑t,(coeff t:ℂ) •historyRadialBasis n L hn 0 (fun _=>false) t

 theorem initialPreparationPacket_eq (n L:ℕ) (hn:0<n) (coeff:Fin (n+1) → ℝ) (x:Cube n) :
    initialPreparationPacket n L hn coeff=∑t,(coeff t:ℂ) •historyRadialBasis n L hn 0 x t := by
  apply Finset.sum_congr rfl
  intro t _
  simp only [historyRadialBasis,Nat.min_zero]
  rw [←matchingPreparationSeed_eq n (fun _=>false),←matchingPreparationSeed_eq n x]

#print axioms historyRadialBasis_orthonormal
#print axioms initialPreparationPacket_eq
end AiMath.Quantum.Hamming
