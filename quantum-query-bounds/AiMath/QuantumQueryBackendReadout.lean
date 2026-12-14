module

public import AiMath.QuantumSuffixReadoutMass
public import AiMath.QuantumQueryBackendStandard

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
attribute [local instance] Classical.propDecidable
open PaperLib.QueryComplexity Cslib.Quantum

noncomputable def queryBackendCanonicalSchedule {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n)
    (U : ℕ→(_root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m ≃ₗᵢ[ℂ]
      _root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m)) (t : ℕ) :=
  directSumUnitary (queryBackendEmbedding d route) (U t)

 theorem queryBackend_embed_oracle_euclidean {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n) (x : Cube n)
    (ψ : _root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m) :
    suffixBitUnitary x (AiMath.QuantumAGZCompat.extendByZero (queryBackendEmbedding d route) ψ)=
      AiMath.QuantumAGZCompat.extendByZero (queryBackendEmbedding d route)
        ((queryBackendStd D d).unitary (fun a=>x (route a)) ψ) := by
  ext p
  have h := congrFun (queryBackend_embed_oracle d route (fun _=>ψ) x) p
  rw [canonical_query_permutation] at h
  exact h

 theorem queryBackendCanonicalRun {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n)
    (U : ℕ→(_root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m ≃ₗᵢ[ℂ]
      _root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m))
    (ψ : _root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m)
    (x : Cube n) (T : ℕ) :
    suffixCanonicalRun (queryBackendCanonicalSchedule d route U)
      (AiMath.QuantumAGZCompat.extendByZero (queryBackendEmbedding d route) ψ) x T=
      AiMath.QuantumAGZCompat.extendByZero (queryBackendEmbedding d route)
        (_root_.QuantumQuery.evalOpAux (queryBackendStd D d) (fun a=>x (route a)) T
          (fun j=>U j.val) ψ) := by
  induction T with
  | zero =>
    change directSumUnitary _ (U 0) _=_
    rw [agz_directSumUnitary_extend]
    rfl
  | succ T ih =>
    change directSumUnitary _ (U (T+1)) (suffixBitUnitary x
      (suffixCanonicalRun _ _ x T))=_
    rw [ih,queryBackend_embed_oracle_euclidean,agz_directSumUnitary_extend]
    rfl

/-- A capped backend algorithm becomes an actual modulus-two readout program
at twice its original query count. Every output event has the same Born mass;
the construction does not assume any success, relation or promise. -/
theorem queryBackend_readout_exists {D X : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (anchor : Fin n) (d : ℕ) (route : D→Fin n)
    (A : _root_.QuantumQuery.QuantumAlgorithm D Bool X)
    (hQ : A.query=queryBackendStd D d) :
    ∃ B : ReadoutAlgorithm n 2
        (QueryWorkspace n (Fintype.card (QueryBackendTag D d)+1)) X (2*A.numQueries),
      ∀x (C : Set X),
      (∑p,if B.readout p∈C then Complex.normSq ((B.finalState x).ofLp p) else 0)=
        A.prob (fun a=>x (route a)) C := by
  classical
  rcases A with ⟨Q,T,U,b,out⟩
  dsimp only at hQ
  subst Q
  let U' : ℕ→(_root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m ≃ₗᵢ[ℂ]
      _root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m) :=
    fun t=>if h:t<T+1 then U ⟨t,h⟩ else LinearIsometryEquiv.refl ℂ _
  let j := queryBackendEmbedding d route
  let v : _root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m := EuclideanSpace.single b 1
  let v' := AiMath.QuantumAGZCompat.extendByZero j v
  have hv : ‖v'‖=1 := by
    rw [LinearIsometry.norm_map]
    simp [v,EuclideanSpace.single,PiLp.norm_single]
  let out' : QueryWorkspace n (Fintype.card (QueryBackendTag D d)+1)→X :=
    Function.extend j out (fun _=>out b)
  let B := suffixReadoutAlgorithm anchor (queryBackendCanonicalSchedule d route U') v' hv out' T
  refine ⟨B,?_⟩
  intro x C
  have hU : (fun k : Fin (T+1)=>U' k.val)=U := by
    funext k
    dsimp only [U']
    rw [dif_pos k.isLt]
  calc
    _ = ∑p,if out' p∈C then Complex.normSq
        ((suffixCanonicalRun (queryBackendCanonicalSchedule d route U') v' x T).ofLp p)
        else 0 := suffixReadout_event_mass anchor _ v' hv out' T x C
    _ = ∑p,if out p∈C then Complex.normSq
        ((_root_.QuantumQuery.evalOpAux (queryBackendStd D d) (fun a=>x (route a)) T U v).ofLp p)
        else 0 := by
      rw [queryBackendCanonicalRun,hU]
      exact suffix_extend_event_mass j out out'
        (fun p=>j.injective.extend_apply out (fun _=>out b) p) _ C
    _ = _ := by
      rw [_root_.QuantumQuery.QuantumAlgorithm.prob_def,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp [Complex.normSq_eq_norm_sq,
        _root_.QuantumQuery.QuantumAlgorithm.finalState,
        _root_.QuantumQuery.QuantumAlgorithm.evalOp,v]

#print axioms queryBackend_readout_exists
end AiMath.Quantum
