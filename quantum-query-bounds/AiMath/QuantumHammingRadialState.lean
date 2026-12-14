module

public import AiMath.QuantumHammingMergeIsometry
public import AiMath.QuantumHammingMatchingRecurrence
public import AiMath.QuantumAGZGramAlgorithmFlag

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

noncomputable def matchingLayerState (n j : ℕ) (x : Cube n) :
    EuclideanSpace ℂ (Layer n j) := WithLp.toLp 2
  (fun M=>((hWeight x M.val/Real.sqrt (Lambda n j x):ℝ):ℂ))

 theorem matchingLayerState_norm (n j : ℕ) (x : Cube n)
    (hj : j≤min (colorSet x false).card (colorSet x true).card) :
    ‖matchingLayerState n j x‖=1 := by
  have hL:=Lambda_pos n j x hj
  have hs : ‖matchingLayerState n j x‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑M : Layer n j,‖((hWeight x M.val/Real.sqrt (Lambda n j x):ℝ):ℂ)‖^2)=1
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow]
    rw [←Finset.sum_div]
    change Lambda n j x/(Real.sqrt (Lambda n j x))^2=1
    rw [Real.sq_sqrt hL.le,div_self hL.ne']
  nlinarith [norm_nonneg (matchingLayerState n j x)]

noncomputable def matchingLayerEmbedding (n j : ℕ) : Layer n j↪Matching n where
  toFun M:=M.val
  inj' _ _ h:=Subtype.ext h

noncomputable def matchingLayerFullState (n j : ℕ) (x : Cube n) :
    EuclideanSpace ℂ (Matching n) :=
  AiMath.QuantumAGZCompat.extendByZero (matchingLayerEmbedding n j) (matchingLayerState n j x)

noncomputable def matchingRadialCoinState (n j : ℕ) (x : Cube n) (coin : Bool) :
    EuclideanSpace ℂ (MatchingCoin n) :=gramFlag coin (matchingLayerFullState n j x)

noncomputable def matchingRadialPhysicalState (n j : ℕ) (x : Cube n) (coin : Bool) :
    EuclideanSpace ℂ (MatchingWalkPort n) :=
  matchingMergeIsometry n (matchingRadialCoinState n j x coin)

 theorem matchingRadialPhysicalState_norm (n j : ℕ) (x : Cube n) (coin : Bool)
    (hj : j≤min (colorSet x false).card (colorSet x true).card) :
    ‖matchingRadialPhysicalState n j x coin‖=1 := by
  change ‖matchingMergeIsometry n (gramFlag coin
    (AiMath.QuantumAGZCompat.extendByZero (matchingLayerEmbedding n j) (matchingLayerState n j x)))‖=1
  rw [(matchingMergeIsometry n).norm_map,(gramFlag coin).norm_map,
    (AiMath.QuantumAGZCompat.extendByZero (matchingLayerEmbedding n j)).norm_map,
    matchingLayerState_norm n j x hj]

 theorem matchingRadialPhysicalState_opposite_inner (n j k : ℕ) (x : Cube n) :
    inner ℂ (matchingRadialPhysicalState n j x true) (matchingRadialPhysicalState n k x false)=0 := by
  rw [matchingRadialPhysicalState,matchingRadialPhysicalState,
    (matchingMergeIsometry n).inner_map_map]
  exact (gramFlag_inner true false _ _).trans (if_neg (by decide))

#print axioms matchingRadialPhysicalState_norm
#print axioms matchingRadialPhysicalState_opposite_inner
end AiMath.Quantum.Hamming
