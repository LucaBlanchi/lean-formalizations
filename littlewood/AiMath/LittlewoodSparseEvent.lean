module

public import AiMath.LittlewoodSparseAlternative
public import OdlyzkoPoonen.Probability.UniformTransport

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- Squared-norm formulation of the event in manuscript Lemma 2.1. The
condition N≤2 deg H expresses the real inequality deg H≥N/2, including odd N. -/
def HasSparseLargeDivisor (N s : ℕ) (p : ℤ[X]) : Prop :=
  ∃ D H : ℤ[X], D≠0 ∧ D.natDegree≤N ∧
    (∑ i ∈ D.support, D.coeff i^2)≤4*(N+1:ℤ) ∧ D.support.card≤s ∧
    H.Monic ∧ N≤2*H.natDegree ∧ H ∣ D ∧ H ∣ p

/-- Probability statement of Lemma 2.1. Its proof is `sparse_lemma_21` in
LittlewoodSparseProbability; defining this proposition alone is not a proof. -/
def SparseLemma21 : Prop :=
  ∃ σ c C : ℝ, 0<σ ∧ 0<c ∧ 0<C ∧ ∀ N : ℕ,
    OdlyzkoPoonen.uniformProbability (fun v : Fin N → Bool =>
      HasSparseLargeDivisor N ⌊σ*(N:ℝ)⌋₊ (signPolynomial v)) ≤ C*Real.exp (-c*N)

/-- Package the reflected deterministic difference as a witness to the exact
sparse-divisor event used in the subsequent probability estimate. -/
theorem integral_factor_sparse_event (d k : ℕ)
    (a U : Fin d → Bool) (b V : Fin (k+1) → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=k+1)
    (horder : d≤k+1) (v : Fin (d+(k+1)) → Bool) (hAB : A*B=signPolynomial v)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (hp : ∀ p r, (p,r) ∈
      [((C (A.coeff 0)*A)*(C (B.coeff 0)*B),rpl),
       (A.reverse*B.reverse,rph),
       ((C (A.coeff 0)*A)*B.reverse,rql),
       (A.reverse*(C (B.coeff 0)*B),rqh)] →
      (∀ i ≤ d+(k+1), i ∈ T → r i=(p.coeff i : ZMod 8)) ∧
      (∀ i ≤ d+(k+1), i ∉ T → p.coeff i=1 ∨ p.coeff i= -1))
    (hneq : A*normalizedReciprocal B≠normalizedReciprocal (signPolynomial v))
    (s : ℕ) (hcap : d+1+2*(smallTargetActiveCount (endLift a U false) (endLift a U true)
      b V T (smallSchedule k (k/2) (le_refl _)) +
      ((smallSchedule k (k/2) (le_refl _)).filter (fun j => j.val∈T)).length)≤s) :
    HasSparseLargeDivisor (d+(k+1)) s (signPolynomial v) := by
  obtain ⟨hnz,hdeg,hnorm,hsupp,hdiv,hlarge⟩ :=
    integral_factor_sparse_alternative d k a U b V A B hA hB hd he horder v hAB
      ha hb T rpl rph rql rqh hp hneq
  let D := factorDifference A B d (k+1)
  refine ⟨reflect (d+(k+1)) D,B,reflect_nonzero D _ hnz,
    natDegree_reflect_le.trans (max_le (le_refl _) hdeg),?_,?_,hB,hlarge,hdiv,?_⟩
  · rw [reflect_square_sum]
    exact hnorm
  · rw [reflect_support_card]
    exact hsupp.trans hcap
  · rw [← hAB]
    exact ⟨A,by ring⟩

#print axioms integral_factor_sparse_event
end AiMath.Littlewood
