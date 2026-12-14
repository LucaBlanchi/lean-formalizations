module

public import AiMath.QuantumAGZWorkspaceEmbedding
public import AiMath.QuantumQueryPhysicalPhase
public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.ExactQuantumQuery

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity

noncomputable def taggedPhaseIndex {n : ℕ} (hn : 0<n) : Option (Fin n)→Fin n
  | none => ⟨0,hn⟩
  | some i => i

noncomputable def taggedPhaseAnswer {n : ℕ} (label : Option (Fin n)) (b : ZMod 2) : ℂ :=
  answerScale*(match label with | none=>1 | some _=>(bitSign (agzAnswerEquiv b):ℂ))

 theorem taggedPhaseAnswer_normSq {n : ℕ} (label : Option (Fin n)) (b : ZMod 2) :
    Complex.normSq (taggedPhaseAnswer label b)=1/2 := by
  cases label with
  | none => simpa [taggedPhaseAnswer] using answerScale_normSq
  | some i =>
    rw [taggedPhaseAnswer,Complex.normSq_mul,answerScale_normSq]
    cases agzAnswerEquiv b <;> norm_num [bitSign]

 theorem taggedPhaseAnswer_mass {n : ℕ} (label : Option (Fin n)) :
    (∑b : ZMod 2,Complex.normSq (taggedPhaseAnswer label b))=1 := by
  simp [taggedPhaseAnswer_normSq]

 theorem taggedPhaseAnswer_oracle {n : ℕ} (hn : 0<n) (label : Option (Fin n))
    (x : Cube n) (b : ZMod 2) :
    taggedPhaseAnswer label (b-(if x (taggedPhaseIndex hn label) then 1 else 0))=
      (optionPhase label x:ℂ)*taggedPhaseAnswer label b := by
  cases label with
  | none => simp [taggedPhaseAnswer,optionPhase]
  | some i =>
    change answerScale*(bitSign (agzAnswerEquiv (b-(if x i then 1 else 0))):ℂ)=
      (bitSign (x i):ℂ)*(answerScale*(bitSign (agzAnswerEquiv b):ℂ))
    rw [agzAnswerEquiv_sub]
    cases hb : agzAnswerEquiv b <;> cases hx : x i <;> simp [bitSign] <;> ring

noncomputable def taggedPhaseVector {n : ℕ} {σ : Type*} (hn : 0<n)
    (label : σ→Option (Fin n)) (v : σ→ℂ) : Fin n×ZMod 2×σ→ℂ :=
  fun p=>if p.1=taggedPhaseIndex hn (label p.2.2) then
    taggedPhaseAnswer (label p.2.2) p.2.1*v p.2.2 else 0

 theorem taggedPhaseVector_mass {n : ℕ} {σ : Type*} [Fintype σ]
    (hn : 0<n) (label : σ→Option (Fin n)) (v : σ→ℂ) :
    (∑p,Complex.normSq (taggedPhaseVector hn label v p))=∑s,Complex.normSq (v s) := by
  classical
  simp only [Fintype.sum_prod_type,taggedPhaseVector,apply_ite,Complex.normSq_mul,
    Complex.normSq_zero]
  rw [Finset.sum_comm]
  calc
    _ = ∑b : ZMod 2,∑s : σ,∑i : Fin n,
        if i=taggedPhaseIndex hn (label s) then
          Complex.normSq (taggedPhaseAnswer (label s) b)*Complex.normSq (v s) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
    _ = ∑b : ZMod 2,∑s : σ,Complex.normSq (taggedPhaseAnswer (label s) b)*Complex.normSq (v s) := by
      simp
    _ = ∑s : σ,(∑b : ZMod 2,Complex.normSq (taggedPhaseAnswer (label s) b))*Complex.normSq (v s) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = _ := by simp only [taggedPhaseAnswer_mass,one_mul]

/-- Tags make all labelled basis vectors orthogonal. Active labels use the
minus answer state; inactive labels use the plus answer state at index zero. -/
noncomputable def taggedPhaseEmbedding {n : ℕ} {σ : Type*} [Fintype σ]
    (hn : 0<n) (label : σ→Option (Fin n)) :
    EuclideanSpace ℂ σ→ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) σ where
  toFun v := WithLp.toLp 2 (taggedPhaseVector hn label v.ofLp)
  map_add' v w := by
    ext p
    by_cases hp : p.1=taggedPhaseIndex hn (label p.2.2) <;> simp [taggedPhaseVector,hp,mul_add]
  map_smul' c v := by
    ext p
    simp [taggedPhaseVector,mul_left_comm,mul_comm]
  norm_map' v := by
    have hh := taggedPhaseVector_mass hn label v.ofLp
    simp_rw [Complex.normSq_eq_norm_sq] at hh
    have hs : ‖WithLp.toLp 2 (taggedPhaseVector hn label v.ofLp)‖^2=‖v‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      exact hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

 theorem taggedPhaseEmbedding_apply {n : ℕ} {σ : Type*} [Fintype σ]
    (hn : 0<n) (label : σ→Option (Fin n)) (v : EuclideanSpace ℂ σ)
    (p : Fin n×ZMod 2×σ) :
    (taggedPhaseEmbedding hn label v).ofLp p=
      if p.1=taggedPhaseIndex hn (label p.2.2) then
        taggedPhaseAnswer (label p.2.2) p.2.1*v.ofLp p.2.2 else 0 := rfl

 theorem taggedPhaseEmbedding_apply_eq_zero {n : ℕ} {σ : Type*} [Fintype σ]
    (hn : 0<n) (label : σ→Option (Fin n)) (v : EuclideanSpace ℂ σ)
    (p : Fin n×ZMod 2×σ) (hv : v.ofLp p.2.2=0) :
    (taggedPhaseEmbedding hn label v).ofLp p=0 := by
  rw [taggedPhaseEmbedding_apply,hv]
  simp

 theorem taggedPhaseEmbedding_oracle {n : ℕ} {σ : Type*} [Fintype σ]
    (hn : 0<n) (label : σ→Option (Fin n)) (x : Cube n) (v : σ→ℂ) :
    modAddOracle 2 x (taggedPhaseEmbedding hn label (WithLp.toLp 2 v))=
      taggedPhaseEmbedding hn label
        (WithLp.toLp 2 (fun s=>(optionPhase (label s) x:ℂ)*v s)) := by
  classical
  ext p
  rw [modAddOracle_apply,taggedPhaseEmbedding_apply,taggedPhaseEmbedding_apply]
  obtain ⟨i,b,s⟩ := p
  by_cases hi : i=taggedPhaseIndex hn (label s)
  · subst i
    simp only [ite_true,WithLp.ofLp_toLp]
    rw [taggedPhaseAnswer_oracle hn]
    ring
  · simp [hi]

#print axioms taggedPhaseEmbedding
#print axioms taggedPhaseEmbedding_oracle
end AiMath.Quantum
