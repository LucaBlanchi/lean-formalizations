module

public import AiMath.QuantumHammingPredecessorPorts

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

noncomputable def predecessorDecode (n : ℕ) : MatchingWalkPort n→Option (Edge n×Bool)
  | none=>none
  | some ⟨_,none⟩=>none
  | some ⟨M,some (i,j)⟩=>if h : i=j then none else
      some (residualPairEdge M i j h,decide (residualRoute M i<residualRoute M j))

 theorem predecessorDecode_port {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val)
    (forward : Bool) : predecessorDecode n (predecessorPort N e he forward)=some (e,forward) := by
  cases forward <;>
    simp only [predecessorPort,Bool.false_eq_true,ite_false,ite_true,predecessorDecode,
      dif_neg (predecessor_indices_ne N e he),dif_neg (predecessor_indices_ne N e he).symm]
  · rw [predecessor_edge_reverse]
    simp only [predecessorIndexLeft,predecessorIndexRight,residualRoute_encode]
    simp [not_lt_of_ge e.property.le]
  · rw [predecessor_edge]
    simp only [predecessorIndexLeft,predecessorIndexRight,residualRoute_encode]
    simp [e.property]

 theorem predecessorPort_injective {n : ℕ} (N : Matching n) :
    Function.Injective (fun p : {e : Edge n // e∈N.val}×Bool=>
      predecessorPort N p.1.val p.1.property p.2) := by
  intro p q hpq
  have hh:=congrArg (predecessorDecode n) hpq
  rw [predecessorDecode_port,predecessorDecode_port] at hh
  have he:=Option.some.inj hh
  apply Prod.ext
  · exact Subtype.ext (Prod.mk.inj he).1
  · exact (Prod.mk.inj he).2

theorem residualEncodedPair_transport {n : ℕ} {M N : Matching n} (h : M=N)
    (u v : Fin n) (hu : u∈residual M) (hv : v∈residual M)
    (hu' : u∈residual N) (hv' : v∈residual N) :
    HEq (some (residualEncode M u hu,residualEncode M v hv))
      (some (residualEncode N u hu',residualEncode N v hv')) := by
  cases h
  rfl

 theorem predecessorPort_successor {n : ℕ} (M : Matching n)
    (i j : Fin (residualCount M)) (hij : i≠j) :
    predecessorPort (residualPairSuccessor M i j hij) (residualPairEdge M i j hij)
      (Finset.mem_insert_self _ _) (decide (residualRoute M i<residualRoute M j))=
        some ⟨M,some (i,j)⟩ := by
  simp only [predecessorPort,predecessorIndexLeft,predecessorIndexRight,
    residualPairSuccessor,erase_insertEdge]
  by_cases hlt : residualRoute M i<residualRoute M j <;> simp [residualPairEdge,hlt]
  all_goals
    have hm : eraseEdge (residualPairSuccessor M i j hij) (residualPairEdge M i j hij)=M :=
      erase_insertEdge M (residualPairEdge M i j hij) (residualPairEdge_disjoint M i j hij)
    have hi : residualRoute M i∈residual (eraseEdge (residualPairSuccessor M i j hij)
        (residualPairEdge M i j hij)) := by rw [hm]; exact residualRoute_mem M i
    have hj : residualRoute M j∈residual (eraseEdge (residualPairSuccessor M i j hij)
        (residualPairEdge M i j hij)) := by rw [hm]; exact residualRoute_mem M j
    have hh:=residualEncodedPair_transport hm (residualRoute M i) (residualRoute M j)
      hi hj (residualRoute_mem M i) (residualRoute_mem M j)
    simpa only [residualEncode_route,residualPairSuccessor,residualPairEdge] using hh

/-- Every nonempty down fiber consists exactly of two oriented predecessors
for each edge of the successor, not merely of an assumed radial basis. -/
theorem downFiber_surjective {n : ℕ} (N : Matching n) (hN : N.val.Nonempty)
    (p : MatchingWalkPort n) (hp : mergeLabel n p=some (false,N)) :
    ∃q : {e : Edge n // e∈N.val}×Bool,predecessorPort N q.1.val q.1.property q.2=p := by
  cases p with
  | none=>
    have he : emptyMatching n=N := (Prod.mk.inj (Option.some.inj hp)).2
    have hz : N.val=∅ := by rw [←he]; rfl
    exfalso
    simpa [hz] using hN
  | some p=>
    rcases p with ⟨M,p⟩
    cases p with
    | none=>simp [mergeLabel] at hp
    | some ij=>
      rcases ij with ⟨i,j⟩
      by_cases hij : i=j
      · simp [mergeLabel,hij] at hp
      · have he : residualPairSuccessor M i j hij=N := by
          simpa only [mergeLabel,dif_neg hij,Option.some.injEq,Prod.mk.injEq,true_and] using hp
        subst N
        refine ⟨(⟨residualPairEdge M i j hij,Finset.mem_insert_self _ _⟩,
          decide (residualRoute M i<residualRoute M j)),?_⟩
        exact predecessorPort_successor M i j hij

noncomputable def predecessorFiberEquiv {n : ℕ} (N : Matching n) (hN : N.val.Nonempty) :
    ({e : Edge n // e∈N.val}×Bool)≃{p : MatchingWalkPort n // mergeLabel n p=some (false,N)} :=
  Equiv.ofBijective
    (fun q=>⟨predecessorPort N q.1.val q.1.property q.2,
      mergeLabel_predecessorPort N q.1.val q.1.property q.2⟩)
    ⟨by intro p q h; exact predecessorPort_injective N (congrArg Subtype.val h),
      by intro p
         obtain ⟨q,hq⟩:=downFiber_surjective N hN p.val p.property
         exact ⟨q,Subtype.ext hq⟩⟩

 theorem downFiber_card {n : ℕ} (N : Matching n) (hN : N.val.Nonempty) :
    Fintype.card {p : MatchingWalkPort n // mergeLabel n p=some (false,N)}=2*N.val.card := by
  rw [←Fintype.card_congr (predecessorFiberEquiv N hN),Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,Nat.mul_comm]

#print axioms downFiber_card
end AiMath.Quantum.Hamming
