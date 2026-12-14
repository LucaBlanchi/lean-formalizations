module

public import AiMath.QuantumHammingLayerSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

 theorem matchingLayerFullState_inner_of_ne (n j k : ℕ) (x : Cube n) (hjk : j≠k) :
    inner ℂ (matchingLayerFullState n j x) (matchingLayerFullState n k x)=0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑M : Matching n,(matchingLayerFullState n k x).ofLp M*
    star ((matchingLayerFullState n j x).ofLp M))=0
  apply Finset.sum_eq_zero
  intro M _
  rw [matchingLayerFullState_apply,matchingLayerFullState_apply]
  by_cases hjM : M.val.card=j
  · have hkM : M.val.card≠k:=fun h=>hjk (hjM.symm.trans h)
    simp [hjM,hkM,hjk]
  · simp [hjM]

 theorem matchingRadialPhysicalState_inner_of_layer_ne (n j k : ℕ) (x : Cube n)
    (hjk : j≠k) (b c : Bool) :
    inner ℂ (matchingRadialPhysicalState n j x b) (matchingRadialPhysicalState n k x c)=0 := by
  rw [matchingRadialPhysicalState,matchingRadialPhysicalState,
    (matchingMergeIsometry n).inner_map_map]
  simp only [matchingRadialCoinState,gramFlag_inner,
    matchingLayerFullState_inner_of_ne n j k x hjk,ite_self]

 theorem matchingRadialPhysicalState_inner_of_coin_ne (n j k : ℕ) (x : Cube n)
    (b c : Bool) (hbc : b≠c) :
    inner ℂ (matchingRadialPhysicalState n j x b) (matchingRadialPhysicalState n k x c)=0 := by
  rw [matchingRadialPhysicalState,matchingRadialPhysicalState,
    (matchingMergeIsometry n).inner_map_map]
  simp only [matchingRadialCoinState,gramFlag_inner,if_neg hbc]

abbrev RadialIndex (n : ℕ) (x : Cube n) :=
  Fin (min (colorSet x false).card (colorSet x true).card+1)×Bool

noncomputable def matchingRadialFrame (n : ℕ) (x : Cube n) :
    RadialIndex n x→EuclideanSpace ℂ (MatchingWalkPort n) :=
  fun p=>matchingRadialPhysicalState n p.1.val x p.2

 theorem matchingRadialFrame_orthonormal (n : ℕ) (x : Cube n) :
    Orthonormal ℂ (matchingRadialFrame n x) := by
  constructor
  · intro p
    exact matchingRadialPhysicalState_norm n p.1.val x p.2 (Nat.le_of_lt_succ p.1.isLt)
  · intro p q hpq
    by_cases hj : p.1=q.1
    · have hcoin : p.2≠q.2:=fun h=>hpq (Prod.ext hj h)
      exact matchingRadialPhysicalState_inner_of_coin_ne n p.1.val q.1.val x p.2 q.2 hcoin
    · have hval : p.1.val≠q.1.val:=fun h=>hj (Fin.ext h)
      exact matchingRadialPhysicalState_inner_of_layer_ne n p.1.val q.1.val x hval p.2 q.2

/-- Input-dependent radial coordinates are an analysis isometry only.
This map is never used as a query-free algorithmic gate or preparation. -/
noncomputable def matchingRadialEmbedding (n : ℕ) (x : Cube n) :
    EuclideanSpace ℂ (RadialIndex n x)→ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) := by
  let L : EuclideanSpace ℂ (RadialIndex n x)→ₗ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) :=
    { toFun:=fun v=>∑p,v.ofLp p •matchingRadialFrame n x p
      map_add':=by intro v w;simp [add_smul,Finset.sum_add_distrib]
      map_smul':=by intro c v;simp [Finset.smul_sum,mul_smul] }
  exact L.isometryOfInner (fun v w=>by
    change inner ℂ (∑p,v.ofLp p •matchingRadialFrame n x p)
      (∑p,w.ofLp p •matchingRadialFrame n x p)=inner ℂ v w
    rw [(matchingRadialFrame_orthonormal n x).inner_sum]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,Complex.star_def]
    apply Finset.sum_congr rfl
    intro p _
    ring)

#print axioms matchingRadialFrame_orthonormal
#print axioms matchingRadialEmbedding
end AiMath.Quantum.Hamming
