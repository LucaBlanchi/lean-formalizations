module

public import AiMath.QuantumRecoveryAmplification
public import AiMath.QuantumQueryBackendReadout

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open _root_.QuantumQuery PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

/-- Actual capped set recovery in the common modulus-two readout model.
The resource bound is uniform on every input; only complete recovery uses the
size promise. Fixed fresh repetition reduces failure without false positives. -/
theorem capped_recovery_readout {n r : ℕ} (anchor : Fin n) (hr : 0<r)
    (route : Fin r→Fin n) (mark : Bool→Bool) (K J : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (T : ℕ)
      (B : ReadoutAlgorithm n 2 W (Finset (Fin r)) T),
      T≤4096*J*Nat.ceil (Real.sqrt ((max K 1:ℝ)*(r:ℝ))) ∧
      ∀x:Cube n,
        let S : Finset (Fin r) := Finset.univ.filter (fun i=>mark (x (route i)))
        (∑p,@ite ℝ (B.readout p⊆S) (Classical.propDecidable _)
          (Complex.normSq ((B.finalState x).ofLp p)) 0)=1 ∧
        (S.card≤K→(∑p,@ite ℝ (B.readout p≠S) (Classical.propDecidable _)
          (Complex.normSq ((B.finalState x).ofLp p)) 0)≤(1/8:ℝ)^J) := by
  classical
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let β : Bool→Fin (2^1) := fun b=>if b then 1 else 0
  have hcode (b : Bool) : finTwoEquiv (β b)=b := by cases b <;> decide
  obtain ⟨L,A,hAQ,hcap,hsem⟩ := grover_multi_find (ι:=Fin r) 1 β
    (fun t=>mark (finTwoEquiv t)) K
  obtain ⟨d,hd⟩ := queryBackend_iter_bhmt (D:=Fin r)
    (Nat.clog 2 (Fintype.card (Fin r))+1) L
  have hQ : A.query=queryBackendStd (Fin r) d := hAQ.trans hd
  obtain ⟨A',hQ',hN',hprop⟩ := recovery_fixed_union A J
  obtain ⟨d',hd'⟩ := queryBackend_iter_std (D:=Fin r) d J
  have hQstd : A'.query=queryBackendStd (Fin r) d' := by
    rw [hQ',hQ]
    exact hd'
  obtain ⟨B,hB⟩ := queryBackend_readout_exists anchor d' route A' hQstd
  refine ⟨QueryWorkspace n (Fintype.card (QueryBackendTag (Fin r) d')+1),inferInstance,
    2*A'.numQueries,B,?_,?_⟩
  · simp only [Fintype.card_fin] at hcap
    calc
      2*A'.numQueries=2*(J*A.numQueries) := by rw [hN']
      _ ≤ 2*(J*(2048*Nat.ceil (Real.sqrt ((max K 1:ℝ)*(r:ℝ))))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left J hcap)
      _ = 4096*J*Nat.ceil (Real.sqrt ((max K 1:ℝ)*(r:ℝ))) := by ring
  · intro x
    let f : Fin r→Bool := fun i=>x (route i)
    let S : Finset (Fin r) := Finset.univ.filter (fun i=>mark (f i))
    have hA : A.prob f {E|E⊆S}=1 ∧ (S.card≤K→(7/8:ℝ)≤A.prob f {S}) := by
      simpa only [hcode] using hsem f
    obtain ⟨hsub,hfail⟩ := hprop f S hA.1
    constructor
    · exact (hB x {E|E⊆S}).trans hsub
    · intro hK
      have hm := hB x ({S}ᶜ)
      have hb : (∑p,@ite ℝ (B.readout p≠S) (Classical.propDecidable _)
          (Complex.normSq ((B.finalState x).ofLp p)) 0)=A'.prob f ({S}ᶜ) := hm
      rw [hb]
      calc
        _ ≤ (A.prob f ({S}ᶜ))^J := hfail
        _ ≤ (1/8:ℝ)^J := by
          apply pow_le_pow_left₀ (A.prob_nonneg f _) _
          rw [A.prob_compl f {S}]
          linarith [(hA.2 hK)]

#print axioms capped_recovery_readout
end AiMath.Quantum
