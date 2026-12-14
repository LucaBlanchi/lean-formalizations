module

public import AiMath.QuantumHammingWordFamily
public import AiMath.QuantumHammingWordOperator

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

noncomputable def wordFamilySlice {n : ℕ} {ι σ : Type*}
    (v : ValueState (Fin n) (ZMod 2) (ι×σ)) (i : ι) :
    ValueState (Fin n) (ZMod 2) σ := WithLp.toLp 2 fun p=>v.ofLp (p.1,p.2.1,i,p.2.2)

 theorem wordFamilyState_apply {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (i : ι) (v : ValueState (Fin n) (ZMod 2) σ) (a : Fin n) (z : ZMod 2) (j : ι) (s : σ) :
    (wordFamilyState i v).ofLp (a,z,j,s)=if j=i then v.ofLp (a,z,s) else 0 := by
  classical
  by_cases hj:j=i
  · subst j
    change (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i) v).ofLp
      (wordFamilyEmbedding i (a,z,s))=_
    rw [agz_extend_apply_emb]
    simp
  · have hnot:(a,z,j,s)∉Set.range (wordFamilyEmbedding (n:=n) (σ:=σ) i) := by
      rintro ⟨p,hp⟩
      exact hj (congrArg (fun p=>p.2.2.1) hp).symm
    change (AiMath.QuantumAGZCompat.extendByZero (wordFamilyEmbedding i) v).ofLp (a,z,j,s)=_
    rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hnot]
    simp [hj]

/-- The orthogonal-fiber decomposition is exact on the whole physical
workspace, including states outside any chosen initialization subspace. -/
theorem wordFamily_decomposition {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (v : ValueState (Fin n) (ZMod 2) (ι×σ)) :
    v=∑i:ι,wordFamilyState i (wordFamilySlice v i) := by
  classical
  ext ⟨a,z,j,s⟩
  simp [WithLp.ofLp_sum,Finset.sum_apply,wordFamilyState_apply,wordFamilySlice]

namespace BitUnitaryWord

/-- The actual unitary of the controlled word is the block-diagonal family
of the actual unitaries of its branches. The unknown input appears solely in
this semantic identity, not in the constructed word's gates. -/
theorem family_operator {n : ℕ} {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι→BitUnitaryWord n σ) (T : ℕ) (hT : ∀i,(P i).queries=T) (x : Cube n) :
    (family P T).operator x=
      fiberUnitary (wordFamilyReindex n ι σ) (fun i=>(P i).operator x) := by
  classical
  let U := (family P T).operator x
  let V := fiberUnitary (wordFamilyReindex n ι σ) (fun i=>(P i).operator x)
  have hcomponent (i:ι) (v:ValueState (Fin n) (ZMod 2) σ) :
      U (wordFamilyState i v)=V (wordFamilyState i v) := by
    change (family P T).operator x (wordFamilyState i v)=
      fiberUnitary (wordFamilyReindex n ι σ) (fun i=>(P i).operator x) (wordFamilyState i v)
    rw [operator_apply,run_family P T hT,wordFamily_gate,operator_apply]
  ext v : 1
  change U v=V v
  calc
    U v=U (∑i,wordFamilyState i (wordFamilySlice v i)) := congrArg U (wordFamily_decomposition v)
    _ = ∑i,U (wordFamilyState i (wordFamilySlice v i)) := by rw [map_sum]
    _ = ∑i,V (wordFamilyState i (wordFamilySlice v i)) :=
      Finset.sum_congr rfl (fun i _=>hcomponent i _)
    _ = V (∑i,wordFamilyState i (wordFamilySlice v i)) := by rw [map_sum]
    _ = V v := congrArg V (wordFamily_decomposition v).symm

end BitUnitaryWord
#print axioms wordFamily_decomposition
#print axioms BitUnitaryWord.family_operator
end AiMath.Quantum.Hamming
