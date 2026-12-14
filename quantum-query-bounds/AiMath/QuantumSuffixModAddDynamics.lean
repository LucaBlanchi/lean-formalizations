module

public import AiMath.QuantumSuffixModAddOracle

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open PaperLib.QueryComplexity
set_option maxRecDepth 5000

/-- Extension by zero intertwines actual permutation unitaries whenever the
basis injection intertwines the underlying permutations. No spectral or
simulation hypothesis is hidden in this finite coordinate identity. -/
theorem suffix_extend_permutation {A B : Type*} [Fintype A] [Fintype B]
    (j : A↪B) (p : Equiv.Perm A) (r : Equiv.Perm B)
    (hjr : ∀a,j (p a)=r (j a)) (ψ : EuclideanSpace ℂ A) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ r
        (AiMath.QuantumAGZCompat.extendByZero j ψ)=
      AiMath.QuantumAGZCompat.extendByZero j
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p ψ) := by
  classical
  ext b
  change (AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp (r.symm b)=_
  by_cases hb : b∈Set.range j
  · obtain ⟨a,rfl⟩ := hb
    have hs : r.symm (j a)=j (p.symm a) := by
      apply r.injective
      rw [r.apply_symm_apply,←hjr,p.apply_symm_apply]
    rw [hs,agz_extend_apply_emb,agz_extend_apply_emb]
    rfl
  · have hs : r.symm b∉Set.range j := by
      rintro ⟨a,ha⟩
      apply hb
      refine ⟨p a,?_⟩
      rw [hjr,ha,r.apply_symm_apply]
    rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hs,
      AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hb]

/-- The suffix's compute/control/uncompute construction is exact for every
complex superposition, not just classical basis inputs. -/
theorem suffixMod_two_query_state {n m : ℕ} (anchor : Fin n) (x : Cube n)
    (ψ : EuclideanSpace ℂ (QueryWorkspace n m)) :
    modAddOracle 2 x (suffixStoredUnitary
      (modAddOracle 2 x (AiMath.QuantumAGZCompat.extendByZero
        (suffixModEmbedding anchor) ψ)))=
      AiMath.QuantumAGZCompat.extendByZero (suffixModEmbedding anchor)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitOraclePermutation x) ψ) := by
  let r := ((suffixModPermutation (QueryWorkspace n m) x).trans
    suffixStoredControl).trans (suffixModPermutation (QueryWorkspace n m) x)
  have hcomp : ((modAddOracle (W:=QueryWorkspace n m) 2 x).trans
      suffixStoredUnitary).trans (modAddOracle 2 x)=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ r := by
    rw [suffixModOracle_eq_permutation]
    ext v p
    rfl
  change (((modAddOracle (W:=QueryWorkspace n m) 2 x).trans
    suffixStoredUnitary).trans (modAddOracle 2 x)) _=_
  rw [hcomp]
  exact suffix_extend_permutation (suffixModEmbedding anchor) (bitOraclePermutation x) r
    (fun p=>(suffixMod_two_query_basis anchor x p).symm) ψ

#print axioms suffix_extend_permutation
#print axioms suffixMod_two_query_state
end AiMath.Quantum
