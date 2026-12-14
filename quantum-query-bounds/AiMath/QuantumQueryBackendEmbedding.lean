module

public import AiMath.QuantumQueryVendor.PaperLib.Computability.QuantumQuery.AdaptiveLasVegas
public import AiMath.QuantumAGZWorkspaceEmbedding

@[expose] public section

/-! Standard-bit oracle transport.

The original index/ancilla tag is retained so padded/inactive indices and
noninjective known coordinate routes remain distinguishable. -/
namespace AiMath.Quantum
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def queryBackendStd (D : Type*) [Fintype D] [Nonempty D] (d : ℕ) :
    _root_.QuantumQuery D Bool :=
  _root_.QuantumQuery.extendQuery (_root_.QuantumQuery.stdBitQuery D) d

abbrev QueryBackendTag (D : Type*) [Fintype D] [Nonempty D] (d : ℕ) :=
  Fin (2^(queryBackendStd D d).m')×
    Fin (2^((queryBackendStd D d).m-(queryBackendStd D d).m'-(queryBackendStd D d).m''))

noncomputable def queryBackendIndex {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n)
    (i : Fin (2^(queryBackendStd D d).m')) : Option (Fin n) :=
  if h : i∈(queryBackendStd D d).Z then some (route ((queryBackendStd D d).τ ⟨i,h⟩)) else none

noncomputable def queryBackendEmbedding {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n) :
    Fin (2^(queryBackendStd D d).m)↪QueryWorkspace n (Fintype.card (QueryBackendTag D d)+1) where
  toFun j:=
    let p:=_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm j
    ((Fintype.equivFin (QueryBackendTag D d) (p.1,p.2.2)).castSucc,
      (queryBackendIndex d route p.1,finTwoEquiv p.2.1))
  inj':=by
    intro j k h
    have ht:=congrArg Prod.fst h
    have htag:=(Fintype.equivFin (QueryBackendTag D d)).injective (Fin.castSucc_inj.mp ht)
    have hb:=finTwoEquiv.injective (congrArg (fun p=>p.2.2) h)
    apply (_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm).injective
    exact Prod.ext (Prod.mk.inj htag).1 (Prod.ext hb (Prod.mk.inj htag).2)

 theorem queryBackendEmbedding_register {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n)
    (i : Fin (2^(queryBackendStd D d).m')) (b : Fin (2^(queryBackendStd D d).m''))
    (w : Fin (2^((queryBackendStd D d).m-(queryBackendStd D d).m'-(queryBackendStd D d).m''))) :
    queryBackendEmbedding d route
        ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm).symm (i,b,w))=
      ((Fintype.equivFin (QueryBackendTag D d) (i,w)).castSucc,
        (queryBackendIndex d route i,finTwoEquiv b)) :=by
  change ((Fintype.equivFin (QueryBackendTag D d)
    (((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm)
      ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm).symm (i,b,w))).1,
     ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm)
      ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm).symm (i,b,w))).2.2)).castSucc,
    (queryBackendIndex d route ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm)
      ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm).symm (i,b,w))).1,
     finTwoEquiv ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm)
      ((_root_.QuantumQuery.registerEquiv (queryBackendStd D d).hm).symm (i,b,w))).2.1)) = _
  simp only [Equiv.apply_symm_apply]

 theorem backend_finTwoEquiv_add_bit (b : Fin 2) (t : Bool) :
    finTwoEquiv (_root_.QuantumQuery.addMod (k:=1) b (if t then 1 else 0))=
      xor (finTwoEquiv b) t :=by
  fin_cases b <;> cases t <;> decide

/-- One unknown-input query becomes exactly one canonical standard bit query.
All route/index computations and the old index/ancilla tag are input independent. -/
theorem queryBackendEmbedding_oracle {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n) (x : Cube n)
    (j : Fin (2^(queryBackendStd D d).m)) :
    queryBackendEmbedding d route
        ((queryBackendStd D d).queryPerm (fun a=>x (route a)) j)=
      bitOraclePermutation x (queryBackendEmbedding d route j) :=by
  classical
  let Q:=queryBackendStd D d
  rw [←(_root_.QuantumQuery.registerEquiv Q.hm).symm_apply_apply j]
  generalize hp : _root_.QuantumQuery.registerEquiv Q.hm j=p
  rcases p with ⟨i,b,w⟩
  by_cases hi : i∈Q.Z
  · rw [_root_.QuantumQuery.queryPerm_apply_register_mem Q _ hi]
    rw [queryBackendEmbedding_register,queryBackendEmbedding_register]
    have hi' : i∈(queryBackendStd D d).Z := hi
    simp only [queryBackendIndex,hi',dite_true,bitOraclePermutation,
      Function.Involutive.toPerm]
    change ((Fintype.equivFin (QueryBackendTag D d) (i,w)).castSucc,
      (some (route (Q.τ ⟨i,hi⟩)),finTwoEquiv
        (_root_.QuantumQuery.addMod (k:=1) b (if x (route (Q.τ ⟨i,hi⟩)) then 1 else 0))))=
      ((Fintype.equivFin (QueryBackendTag D d) (i,w)).castSucc,
        (some (route (Q.τ ⟨i,hi⟩)),xor (finTwoEquiv b) (x (route (Q.τ ⟨i,hi⟩)))))
    exact congrArg (fun c : Bool=>
      ((Fintype.equivFin (QueryBackendTag D d) (i,w)).castSucc,
        (some (route (Q.τ ⟨i,hi⟩)),c)))
      (backend_finTwoEquiv_add_bit (show Fin 2 from b) (x (route (Q.τ ⟨i,hi⟩))))
  · rw [_root_.QuantumQuery.queryPerm_apply_register_notMem Q _ hi]
    rw [queryBackendEmbedding_register]
    have hi' : i∉(queryBackendStd D d).Z := hi
    simp [queryBackendIndex,hi',bitOraclePermutation,Function.Involutive.toPerm]

#print axioms queryBackendEmbedding_oracle
end AiMath.Quantum
