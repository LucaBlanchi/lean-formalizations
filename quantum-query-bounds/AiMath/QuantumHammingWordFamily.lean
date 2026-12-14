module

public import AiMath.QuantumHammingCanonicalWord
public import AiMath.QuantumAEVendor.CslibFrontier.Foundations.Quantum.Bipartite

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

/-- Move a known control label into a separate tensor factor. -/
def wordFamilyReindex (n : ℕ) (ι σ : Type*) :
    (Fin n×ZMod 2×(ι×σ))≃ι×(Fin n×ZMod 2×σ) where
  toFun p:=(p.2.2.1,p.1,p.2.1,p.2.2.2)
  invFun p:=(p.2.1,p.2.2.1,p.1,p.2.2.2)
  left_inv p:=by rcases p with ⟨a,z,i,s⟩; rfl
  right_inv p:=by rcases p with ⟨i,a,z,s⟩; rfl

def wordFamilyEmbedding {n : ℕ} {ι σ : Type*} (i : ι) :
    (Fin n×ZMod 2×σ)↪(Fin n×ZMod 2×(ι×σ)) where
  toFun p:=(p.1,p.2.1,i,p.2.2)
  inj':=by
    intro p q h
    have h1:=congrArg Prod.fst h
    have h2:=congrArg (fun z=>z.2.1) h
    have h3:=congrArg (fun z=>z.2.2.2) h
    exact Prod.ext h1 (Prod.ext h2 h3)

noncomputable def wordFamilyState {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (i : ι) (v : ValueState (Fin n) (ZMod 2) σ) :
    ValueState (Fin n) (ZMod 2) (ι×σ) :=
  AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i) v

/-- A controlled known gate acts on its selected orthogonal fiber. -/
theorem word_fiberUnitary_extendByZero {P B A : Type*} [Fintype P] [Fintype B] [Fintype A]
    (e : P≃B×A) (b₀ : B)
    (U : B→(EuclideanSpace ℂ A≃ₗᵢ[ℂ]EuclideanSpace ℂ A)) (ψ : EuclideanSpace ℂ A) :
    let j : A↪P := ⟨fun a=>e.symm (b₀,a),fun _ _ h=>(Prod.mk.inj (e.symm.injective h)).2⟩
    fiberUnitary e U (AiMath.QuantumAGZCompat.extendByZero j ψ)=
      AiMath.QuantumAGZCompat.extendByZero j (U b₀ ψ) := by
  classical
  intro j
  ext p
  rw [fiberUnitary_apply]
  by_cases hb:(e p).1=b₀
  · have hp:p=j (e p).2 := by
      change p=e.symm (b₀,(e p).2)
      rw [←hb,e.symm_apply_apply]
    have harg : (WithLp.toLp 2 fun a=>
        (AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp (e.symm ((e p).1,a)))=ψ := by
      ext a
      rw [hb]
      exact agz_extend_apply_emb j ψ a
    rw [harg,hb]
    conv_rhs=>rw [hp]
    rw [agz_extend_apply_emb]
  · have hnot:p∉Set.range j := by
      rintro ⟨a,rfl⟩
      apply hb
      change (e (e.symm (b₀,a))).1=b₀
      rw [e.apply_symm_apply]
    have hzero : (WithLp.toLp 2 fun a=>
        (AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp (e.symm ((e p).1,a)))=0 := by
      ext a
      have ha:e.symm ((e p).1,a)∉Set.range j := by
        rintro ⟨a',h⟩
        exact hb (Prod.mk.inj (e.symm.injective h)).1.symm
      exact AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero ha ψ
    rw [hzero,map_zero,AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hnot]
    rfl

 theorem wordFamily_gate {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (U : ι→(ValueState (Fin n) (ZMod 2) σ≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) σ))
    (i : ι) (v : ValueState (Fin n) (ZMod 2) σ) :
    fiberUnitary (wordFamilyReindex n ι σ) U (wordFamilyState i v)=
      wordFamilyState i (U i v) :=
  word_fiberUnitary_extendByZero (wordFamilyReindex n ι σ) i U v

/-- The ordinary input oracle leaves the control register unchanged. -/
theorem wordFamily_oracle {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (i : ι) (x : Cube n) (v : ValueState (Fin n) (ZMod 2) σ) :
    modAddOracle 2 x (wordFamilyState i v)=wordFamilyState i (modAddOracle 2 x v) := by
  classical
  ext ⟨a,z,j,s⟩
  rw [modAddOracle_apply]
  by_cases hj:j=i
  · subst j
    change (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i) v).ofLp
        (wordFamilyEmbedding i (a,z-(if x a then 1 else 0),s))=
      (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i)
        (modAddOracle 2 x v)).ofLp (wordFamilyEmbedding i (a,z,s))
    rw [agz_extend_apply_emb,agz_extend_apply_emb,modAddOracle_apply]
  · have hnot (z':ZMod 2):(a,z',j,s)∉Set.range (wordFamilyEmbedding (n:=n) (σ:=σ) i) := by
      rintro ⟨p,hp⟩
      exact hj (congrArg (fun p=>p.2.2.1) hp).symm
    change (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i) v).ofLp
        (a,z-(if x a then 1 else 0),j,s)=
      (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i)
        (modAddOracle 2 x v)).ofLp (a,z,j,s)
    rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero (hnot _),
      AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero (hnot _)]

namespace BitUnitaryWord

/-- Coherent control of complete query words. No register is measured and
neither the gates nor the schedule depend on the unknown input. -/
noncomputable def family {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι→BitUnitaryWord n σ) (T : ℕ) : BitUnitaryWord n (ι×σ) where
  queries:=T
  gate t:=fiberUnitary (wordFamilyReindex n ι σ) (fun i=>(P i).gate t)

 theorem family_queries {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι→BitUnitaryWord n σ) (T : ℕ) : (family P T).queries=T := rfl

 theorem family_runValue {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι→BitUnitaryWord n σ) (T : ℕ) (x : Cube n) (i : ι)
    (v : ValueState (Fin n) (ZMod 2) σ) (t : ℕ) :
    runValue (modAddStep 2) (fun s=>((family P T).gate s).toLinearIsometry)
        (wordFamilyState i v) x t=
      wordFamilyState i
        (runValue (modAddStep 2) (fun s=>((P i).gate s).toLinearIsometry) v x t) := by
  induction t with
  | zero=>
    rw [runValue_modAddStep_zero,runValue_modAddStep_zero]
    exact wordFamily_gate _ i v
  | succ t ih=>
    rw [runValue_modAddStep_succ,runValue_modAddStep_succ,ih,wordFamily_oracle]
    exact wordFamily_gate _ i _

 theorem run_family {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι→BitUnitaryWord n σ) (T : ℕ) (hT : ∀i,(P i).queries=T)
    (x : Cube n) (i : ι) (v : ValueState (Fin n) (ZMod 2) σ) :
    (family P T).run x (wordFamilyState i v)=wordFamilyState i ((P i).run x v) := by
  change runValue (modAddStep 2) (fun s=>((family P T).gate s).toLinearIsometry)
      (wordFamilyState i v) x T=_
  rw [family_runValue]
  unfold run
  rw [hT i]

 theorem run_sum {n : ℕ} {σ ι : Type*} [Fintype σ] [Fintype ι]
    (P : BitUnitaryWord n σ) (x : Cube n) (v : ι→ValueState (Fin n) (ZMod 2) σ) :
    P.run x (∑i,v i)=∑i,P.run x (v i) := by
  have h : ∀t,runValue (modAddStep 2) (fun s=>(P.gate s).toLinearIsometry) (∑i,v i) x t=
      ∑i,runValue (modAddStep 2) (fun s=>(P.gate s).toLinearIsometry) (v i) x t := by
    intro t
    induction t with
    | zero=>simp only [runValue_modAddStep_zero,map_sum]
    | succ t ih=>simp only [runValue_modAddStep_succ,ih,map_sum]
  exact h P.queries

end BitUnitaryWord

 theorem wordFamily_canonicalEncoding {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]
    (hn : 0<n) (i : ι) (v : EuclideanSpace ℂ σ) :
    wordFamilyState i (canonicalWordEmbedding hn v)=
      canonicalWordEmbedding hn (prodState (ket i) v) := by
  classical
  ext ⟨a,z,j,s⟩
  by_cases hj:j=i
  · subst j
    change (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i)
      (canonicalWordEmbedding hn v)).ofLp (wordFamilyEmbedding i (a,z,s))=_
    rw [agz_extend_apply_emb]
    simp [canonicalWordEmbedding,taggedPhaseEmbedding_apply,prodState_apply,ket_apply]
  · have hnot:(a,z,j,s)∉Set.range (wordFamilyEmbedding (n:=n) (σ:=σ) i) := by
      rintro ⟨p,hp⟩
      exact hj (congrArg (fun p=>p.2.2.1) hp).symm
    change (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i)
      (canonicalWordEmbedding hn v)).ofLp (a,z,j,s)=_
    rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hnot]
    simp [canonicalWordEmbedding,taggedPhaseEmbedding_apply,prodState_apply,ket_apply,hj,Ne.symm hj]

/-- The target family F appears only in correctness. The constructed gates
are determined solely by P and the known classical control register. -/
theorem wordFamily_run_canonical {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]
    (hn : 0<n) (P : ι→BitUnitaryWord n σ) (T : ℕ) (hT : ∀i,(P i).queries=T)
    (F : ι→Cube n→EuclideanSpace ℂ σ→EuclideanSpace ℂ σ)
    (hP : ∀i x v,(P i).run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn (F i x v))
    (x : Cube n) (i : ι) (v : EuclideanSpace ℂ σ) :
    (BitUnitaryWord.family P T).run x (canonicalWordEmbedding hn (prodState (ket i) v))=
      canonicalWordEmbedding hn (prodState (ket i) (F i x v)) := by
  rw [←wordFamily_canonicalEncoding,BitUnitaryWord.run_family P T hT,hP,
    wordFamily_canonicalEncoding]

#print axioms BitUnitaryWord.run_family
#print axioms BitUnitaryWord.run_sum
#print axioms wordFamily_run_canonical
end AiMath.Quantum.Hamming
