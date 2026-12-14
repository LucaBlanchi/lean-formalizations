module

public import AiMath.QuantumHammingMergeNormalization

@[expose] public section

/-! Embedding of the signed matching and coin, extended by a free coin flip. -/
namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

noncomputable def mergeFiberSize {n : ℕ} (b : MatchingCoin n) : ℕ :=
  if b.1 then 1 else if b.2.val=∅ then 1 else 2*b.2.val.card

 theorem mergeFiberSize_pos {n : ℕ} (b : MatchingCoin n) : 0<mergeFiberSize b :=by
  rcases b with ⟨b,N⟩
  cases b
  · by_cases h : N.val=∅
    · simp [mergeFiberSize,h]
    · simp only [mergeFiberSize,Bool.false_eq_true,ite_false,if_neg h]
      exact Nat.mul_pos (by decide) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
  · simp [mergeFiberSize]

 theorem mergeFiber_card (n : ℕ) (b : MatchingCoin n) :
    (Finset.univ.filter (fun p=>mergeLabel n p=some b)).card=mergeFiberSize b :=by
  classical
  rcases b with ⟨b,N⟩
  cases b
  · by_cases h : N.val=∅
    · have he : N=emptyMatching n:=Subtype.ext h
      subst N
      have hs : (Finset.univ.filter (fun p=>mergeLabel n p=some (false,emptyMatching n)))={none} := by
        ext p
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
          mergeLabel_empty_down_iff]
      rw [hs,Finset.card_singleton]
      simp [mergeFiberSize,emptyMatching]
    · have hN : N.val.Nonempty:=Finset.nonempty_iff_ne_empty.mpr h
      rw [←Fintype.card_subtype (fun p=>mergeLabel n p=some (false,N)),downFiber_card N hN]
      simp [mergeFiberSize,h]
  · have hs : (Finset.univ.filter (fun p=>mergeLabel n p=some (true,N)))={some ⟨N,none⟩} := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,mergeLabel_up_iff]
    rw [hs,Finset.card_singleton]
    simp [mergeFiberSize]

 theorem mergeCoefficient_fiber_norm (n : ℕ) (p : MatchingWalkPort n)
    (b : MatchingCoin n) (hp : mergeLabel n p=some b) :
    ‖mergeCoefficient n p‖^2=(mergeFiberSize b:ℝ)⁻¹ :=by
  rcases b with ⟨b,N⟩
  cases b
  · by_cases h : N.val=∅
    · have he : N=emptyMatching n:=Subtype.ext h
      subst N
      have heq : p=none:=(mergeLabel_empty_down_iff n p).mp hp
      subst p
      simp [mergeCoefficient,mergeFiberSize,emptyMatching]
    · have hN : N.val.Nonempty:=Finset.nonempty_iff_ne_empty.mpr h
      obtain ⟨q,hq⟩:=downFiber_surjective N hN p hp
      rw [←hq,mergeCoefficient_predecessorPort]
      have hn:=hamming_unitPhase_invSqrt_norm (2*N.val.card) (1:ℂ) (by simp)
      cases hforward : q.2 <;>
        simpa only [hforward,Bool.false_eq_true,ite_false,ite_true,norm_neg,one_mul,
          mergeFiberSize,if_neg h,Nat.cast_mul,Nat.cast_ofNat] using hn
  · have heq : p=some ⟨N,none⟩:=(mergeLabel_up_iff N p).mp hp
    subst p
    simp [mergeCoefficient,mergeFiberSize]

 theorem merge_fiber_mass (n : ℕ) :
    ∀b : MatchingCoin n,(∑p,if mergeLabel n p=some b then ‖mergeCoefficient n p‖^2 else 0)=1 := by
  intro b
  calc
    _ = ∑p : MatchingWalkPort n,if mergeLabel n p=some b then (mergeFiberSize b:ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : mergeLabel n p=some b
      · rw [if_pos hp,if_pos hp,mergeCoefficient_fiber_norm n p b hp]
      · rw [if_neg hp,if_neg hp]
    _ = (mergeFiberSize b:ℝ)*(mergeFiberSize b:ℝ)⁻¹ := by
      letI : DecidablePred (fun p : MatchingWalkPort n=>mergeLabel n p=some b) :=
        fun p=>inferInstanceAs (Decidable (mergeLabel n p=some b))
      have hf:=Finset.sum_filter (s:=Finset.univ)
        (fun p : MatchingWalkPort n=>mergeLabel n p=some b)
        (fun _ : MatchingWalkPort n=>(mergeFiberSize b:ℝ)⁻¹)
      calc
        _ = (∑ p ∈ Finset.univ.filter (fun p : MatchingWalkPort n=>mergeLabel n p=some b),
              (mergeFiberSize b:ℝ)⁻¹) := by
          calc
            _ = (∑ a : MatchingWalkPort n,if mergeLabel n a=some b then (mergeFiberSize b:ℝ)⁻¹ else 0) := by
              apply Finset.sum_congr rfl
              intro a _
              split_ifs <;> rfl
            _ = _ := hf.symm
        _ = _ := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          have hc : (Finset.univ.filter (fun p : MatchingWalkPort n=>mergeLabel n p=some b)).card=
              mergeFiberSize b := by
            convert mergeFiber_card n b using 1
            congr 1
            ext p
            simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          rw [hc]
    _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mergeFiberSize_pos b)))

/-- The full matching/coin basis embeds isometrically in the actual finite
port space. Nonempty down states have 2|N| signed predecessor amplitudes. -/
noncomputable def matchingMergeIsometry (n : ℕ) :
    EuclideanSpace ℂ (MatchingCoin n)→ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) :=
  hammingFiberIsometry (mergeLabel n) (mergeCoefficient n) (by
    intro b
    convert merge_fiber_mass n b using 1
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> rfl)

 theorem matchingMergeIsometry_apply (n : ℕ) (v : EuclideanSpace ℂ (MatchingCoin n))
    (p : MatchingWalkPort n) : (matchingMergeIsometry n v).ofLp p=
      match mergeLabel n p with | none=>0 | some b=>mergeCoefficient n p*v.ofLp b := by
  unfold matchingMergeIsometry
  rw [hammingFiberIsometry_apply]
  cases hl : mergeLabel n p <;> rfl

noncomputable def matchingCoinFlipAction (n : ℕ) (v : EuclideanSpace ℂ (MatchingCoin n)) :
    EuclideanSpace ℂ (MatchingCoin n) :=WithLp.toLp 2 (fun p=>v.ofLp (!p.1,p.2))

noncomputable def matchingCoinFlip (n : ℕ) :
    EuclideanSpace ℂ (MatchingCoin n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingCoin n) where
  toLinearEquiv :=
    { toFun:=matchingCoinFlipAction n
      invFun:=matchingCoinFlipAction n
      left_inv:=by intro v;ext p;rcases p with ⟨b,N⟩;cases b <;>rfl
      right_inv:=by intro v;ext p;rcases p with ⟨b,N⟩;cases b <;>rfl
      map_add':=by intro v w;ext p;rfl
      map_smul':=by intro c v;ext p;rfl }
  norm_map':=by
    intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [matchingCoinFlipAction,WithLp.ofLp_toLp,Fintype.sum_prod_type,
      Fintype.sum_bool,Bool.not_false,Bool.not_true]
    exact add_comm _ _

/-- A fixed unitary on every port, including junk, implements the coin flip
on the actual embedded matching/coin subspace. It uses no input oracle. -/
theorem matchingMerge_coinFlip_unitary_exists (n : ℕ) :
    ∃ U : EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n),
      ∀v,U (matchingMergeIsometry n v)=matchingMergeIsometry n (matchingCoinFlip n v) :=
  hamming_unitary_lift_isometry (matchingMergeIsometry n) (matchingCoinFlip n)

#print axioms merge_fiber_mass
#print axioms matchingMerge_coinFlip_unitary_exists
end AiMath.Quantum.Hamming
