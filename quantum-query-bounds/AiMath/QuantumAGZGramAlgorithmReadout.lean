module

public import AiMath.QuantumAGZGramAlgorithmFlag
public import AiMath.QuantumAGZTaggedPhaseEmbedding
public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.ExactQuantumComposition

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- The operational converse for two phase queries. All three vector-family
conditions are finite Gram identities; actual input-independent unitaries
and an exact binary readout are constructed from them. -/
theorem readout_of_two_phase_gram {n : ℕ} (hn : 0<n) (f : Cube n→Bool)
    {κ : Type} [Fintype κ] (label : κ→Option (Fin n))
    (a : EuclideanSpace ℂ κ) (b : Cube n→EuclideanSpace ℂ κ) (ha : ‖a‖=1)
    (hfirst : ∀ x y,inner ℂ (gramPhase label x a) (gramPhase label y a)=inner ℂ (b x) (b y))
    (hcross : ∀ x y,f x≠f y→inner ℂ (gramPhase label x (b x)) (gramPhase label y (b y))=0) :
    ReadoutComputableInMod 2 f 2 := by
  classical
  let σ := Bool×κ
  let lab : σ→Option (Fin n) := fun s=>label s.2
  let E := taggedPhaseEmbedding hn lab
  have horacle (x : Cube n) (flag : Bool) (v : EuclideanSpace ℂ κ) :
      modAddOracle 2 x (E (gramFlag flag v))=E (gramFlag flag (gramPhase label x v)) := by
    have h := taggedPhaseEmbedding_oracle hn lab x (gramFlag flag v).ofLp
    rw [WithLp.toLp_ofLp] at h
    change modAddOracle 2 x (E (gramFlag flag v))=E (gramPhase lab x (gramFlag flag v)) at h
    rw [gramPhase_flag] at h
    exact h
  let v₀ := E (gramFlag false a)
  let v₁ : Cube n→ValueState (Fin n) (ZMod 2) σ := fun x=>E (gramFlag false (b x))
  let v₂ : Cube n→ValueState (Fin n) (ZMod 2) σ :=
    fun x=>E (gramFlag (f x) (gramPhase label x (b x)))
  have hg₁ (x y : Cube n) :
      inner ℂ (modAddOracle 2 x v₀) (modAddOracle 2 y v₀)=inner ℂ (v₁ x) (v₁ y) := by
    dsimp only [v₀,v₁]
    rw [horacle,horacle,E.inner_map_map,E.inner_map_map,gramFlag_inner,gramFlag_inner]
    simpa using hfirst x y
  obtain ⟨U₁,hU₁⟩ := exists_unitary_of_equal_gram (fun x=>modAddOracle 2 x v₀) v₁ hg₁
  have hg₂ (x y : Cube n) :
      inner ℂ (modAddOracle 2 x (v₁ x)) (modAddOracle 2 y (v₁ y))=inner ℂ (v₂ x) (v₂ y) := by
    dsimp only [v₁,v₂]
    rw [horacle,horacle,E.inner_map_map,E.inner_map_map,gramFlag_inner,gramFlag_inner]
    by_cases hxy : f x=f y
    · simp [hxy]
    · simp [hxy,hcross x y hxy]
  obtain ⟨U₂,hU₂⟩ := exists_unitary_of_equal_gram (fun x=>modAddOracle 2 x (v₁ x)) v₂ hg₂
  let A : ReadoutAlgorithm n 2 σ Bool 2 :=
    { init:=v₀
      norm_init:=by simpa only [v₀,E.norm_map,(gramFlag false).norm_map] using ha
      unitary:=fun t=>if t=1 then U₁ else if t=2 then U₂ else LinearIsometryEquiv.refl ℂ _
      readout:=fun p=>p.2.2.1 }
  have hfinal (x : Cube n) : A.finalState x=v₂ x := by
    rw [ReadoutAlgorithm.finalState_eq_runValue,runValue_modAddStep_succ,
      runValue_modAddStep_succ,runValue_modAddStep_zero]
    simp only [A,show (2:ℕ)≠1 by decide,show (1:ℕ)≠2 by decide,
      show (0:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,ite_false,ite_true,
      LinearIsometryEquiv.coe_refl,id_eq]
    rw [hU₁,hU₂]
  refine ⟨σ,inferInstance,A,fun x p hp=>?_⟩
  rw [hfinal]
  apply taggedPhaseEmbedding_apply_eq_zero hn lab
  change (gramFlag (f x) (gramPhase label x (b x))) (p.2.2.1,p.2.2.2)=0
  rw [gramFlag_apply]
  exact if_neg hp

/-- A rigorous two-query Gram certificate yields a literal exact binary
readout algorithm, before any infimum over physical algorithms is taken. -/
theorem readout_of_two_query_gram (n : ℕ) (hn : 0<n) (f : Cube n→Bool)
    (M : Option (Fin n)→Matrix (Cube n) (Cube n) ℝ)
    (hM : ∀ i,(M i).PosSemidef)
    (hsum : ∀ x y,∑ i,M i x y=(1/(n+1:ℝ))*∑ i,optionPhase i x*optionPhase i y)
    (hcross : ∀ x y,f x≠f y→∑ i,optionPhase i x*optionPhase i y*M i x y=0) :
    ReadoutComputableInMod 2 f 2 := by
  obtain ⟨a,b,ha,hfirst,horth⟩ := two_query_gram_vector_data n f M hM hsum hcross
  exact readout_of_two_phase_gram hn f Prod.fst a b ha hfirst horth

#print axioms readout_of_two_phase_gram
#print axioms readout_of_two_query_gram
end AiMath.Quantum
