module

public import AiMath.QuantumHammingRadialWalk

@[expose] public section

/-! A physical real-stencil variant of the matching walk. It uses W after
an input-independent coin phase Z, and prepares the unphased packet.
No equality W=V or unproved carrier conjugacy is used. -/
namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

noncomputable def matchingCoinPhaseAction (n : ℕ) (v : EuclideanSpace ℂ (MatchingCoin n)) :
    EuclideanSpace ℂ (MatchingCoin n) :=WithLp.toLp 2
  (fun p=>if p.1 then v.ofLp p else -v.ofLp p)

noncomputable def matchingCoinPhase (n : ℕ) :
    EuclideanSpace ℂ (MatchingCoin n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingCoin n) where
  toLinearEquiv:=
    { toFun:=matchingCoinPhaseAction n
      invFun:=matchingCoinPhaseAction n
      left_inv:=by intro v;ext p;rcases p with ⟨b,M⟩;cases b <;>simp [matchingCoinPhaseAction]
      right_inv:=by intro v;ext p;rcases p with ⟨b,M⟩;cases b <;>simp [matchingCoinPhaseAction]
      map_add':=by intro v w;ext p;rcases p with ⟨b,M⟩;cases b <;>simp [matchingCoinPhaseAction,neg_add] <;>abel
      map_smul':=by intro c v;ext p;rcases p with ⟨b,M⟩;cases b <;>simp [matchingCoinPhaseAction] }
  norm_map':=by
    intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro p _
    rcases p with ⟨b,M⟩
    cases b <;>simp [matchingCoinPhaseAction]

 theorem matchingCoinPhase_unitary_exists (n : ℕ) :
    ∃ Z : EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n),
      ∀v,Z (matchingMergeIsometry n v)=matchingMergeIsometry n (matchingCoinPhase n v) :=
  hamming_unitary_lift_isometry (matchingMergeIsometry n) (matchingCoinPhase n)

noncomputable def matchingFreeCoinPhase (n : ℕ) :
    EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) :=
  Classical.choose (matchingCoinPhase_unitary_exists n)

 theorem matchingFreeCoinPhase_embedded (n : ℕ) (v : EuclideanSpace ℂ (MatchingCoin n)) :
    matchingFreeCoinPhase n (matchingMergeIsometry n v)=
      matchingMergeIsometry n (matchingCoinPhase n v) :=
  Classical.choose_spec (matchingCoinPhase_unitary_exists n) v

 theorem matchingFreeCoinPhase_radial (n j : ℕ) (x : Cube n) (coin : Bool) :
    matchingFreeCoinPhase n (matchingRadialPhysicalState n j x coin)=
      (if coin then (1:ℂ) else -1) •matchingRadialPhysicalState n j x coin := by
  simp only [matchingRadialPhysicalState]
  rw [matchingFreeCoinPhase_embedded,←map_smul (matchingMergeIsometry n)]
  congr 1
  ext p
  rcases p with ⟨b,M⟩
  change (if b then (matchingRadialCoinState n j x coin).ofLp (b,M) else
      -(matchingRadialCoinState n j x coin).ofLp (b,M))=
    (if coin then (1:ℂ) else -1)*(matchingRadialCoinState n j x coin).ofLp (b,M)
  simp only [matchingRadialCoinState,gramFlag_apply]
  cases coin <;> cases b <;>simp

noncomputable def matchingRealWalk (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) : EuclideanSpace ℂ (MatchingWalkPort n) :=
  matchingPhysicalWalk n x (matchingFreeCoinPhase n v)

 theorem matchingRealWalk_one_query (n : ℕ) (hn : 0<n) :
    ∃ U₀ U₁ : ValueState (Fin n) (ZMod 2) (MatchingWalkPort n)≃ₗᵢ[ℂ]
        ValueState (Fin n) (ZMod 2) (MatchingWalkPort n),
      ∀x : Cube n,∀v : EuclideanSpace ℂ (MatchingWalkPort n),
        U₁ (modAddOracle 2 x (U₀ (taggedPhaseEmbedding hn (walkSignal n) v)))=
          taggedPhaseEmbedding hn (walkSignal n) (matchingRealWalk n x v) := by
  let E:=taggedPhaseEmbedding hn (walkSignal n)
  obtain ⟨U₀,U₁,hU⟩:=matchingPhysicalWalk_one_query n hn
  obtain ⟨T,hT⟩:=hamming_unitary_lift_isometry E (matchingFreeCoinPhase n)
  refine ⟨T.trans U₀,U₁,fun x v=>?_⟩
  change U₁ (modAddOracle 2 x (U₀ (T (E v))))=E (matchingRealWalk n x v)
  rw [hT,hU]
  rfl

 theorem matchingRealWalk_radial_up (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    matchingRealWalk n x (matchingRadialPhysicalState n j x true)=
      (radialBeta n j x:ℂ) •matchingRadialPhysicalState n (j+1) x true+
      (radialMu n j x:ℂ) •matchingRadialPhysicalState n j x false := by
  unfold matchingRealWalk
  rw [matchingFreeCoinPhase_radial]
  simp only [ite_true,one_smul]
  rw [matchingPhysicalWalk_radial_up n j x hj]
  exact add_comm _ _

 theorem matchingRealWalk_radial_down (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    matchingRealWalk n x (matchingRadialPhysicalState n (j+1) x false)=
      (radialMu n j x:ℂ) •matchingRadialPhysicalState n (j+1) x true-
      (radialBeta n j x:ℂ) •matchingRadialPhysicalState n j x false := by
  unfold matchingRealWalk
  rw [matchingFreeCoinPhase_radial]
  unfold matchingPhysicalWalk
  rw [matchingPhysicalSampler_smul,map_smul]
  change (-1:ℂ) •matchingPhysicalWalk n x (matchingRadialPhysicalState n (j+1) x false)=_
  rw [matchingPhysicalWalk_radial_down n j x hj]
  simp only [neg_one_smul]
  abel

#print axioms matchingRealWalk_one_query
#print axioms matchingRealWalk_radial_up
#print axioms matchingRealWalk_radial_down
end AiMath.Quantum.Hamming
