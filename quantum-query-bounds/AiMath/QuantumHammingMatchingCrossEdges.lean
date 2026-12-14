module

public import AiMath.QuantumHammingMatchingColors

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators

abbrev ColorIndex {n : ℕ} (S : Finset (Fin n)) (x : Fin n→Bool) (b : Bool) :=
  {i : Fin n // i∈S ∧x i=b}

abbrev CrossEdge {n : ℕ} (S : Finset (Fin n)) (x : Fin n→Bool) :=
  {e : Edge n // endpoints e⊆S ∧x e.val.1≠x e.val.2}

def crossToPair {n : ℕ} (S : Finset (Fin n)) (x : Fin n→Bool) (e : CrossEdge S x) :
    ColorIndex S x false×ColorIndex S x true := by
  have hc:=e.property.2
  have hu : e.val.val.1∈S:=e.property.1 (by simp [endpoints])
  have hv : e.val.val.2∈S:=e.property.1 (by simp [endpoints])
  by_cases h : x e.val.val.1=false
  · exact (⟨e.val.val.1,hu,h⟩,⟨e.val.val.2,hv,by
      cases hh : x e.val.val.2 <;> simp_all⟩)
  · exact (⟨e.val.val.2,hv,by cases hh : x e.val.val.2 <;> simp_all⟩,
      ⟨e.val.val.1,hu,by cases hh : x e.val.val.1 <;> simp_all⟩)

def pairToCross {n : ℕ} (S : Finset (Fin n)) (x : Fin n→Bool)
    (p : ColorIndex S x false×ColorIndex S x true) : CrossEdge S x := by
  have hne : p.1.val≠p.2.val :=by
    intro h
    have hh:=p.1.property.2
    rw [h,p.2.property.2] at hh
    cases hh
  refine ⟨edgeOfDistinct p.1.val p.2.val hne,?_,?_⟩
  · rw [endpoints_edgeOfDistinct]
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact p.1.property.1
    · exact p.2.property.1
  · by_cases h : p.1.val<p.2.val <;>
      simp [edgeOfDistinct,h,p.1.property.2,p.2.property.2]

 theorem pairToCross_endpoints {n : ℕ} (S : Finset (Fin n)) (x : Fin n→Bool)
    (p : ColorIndex S x false×ColorIndex S x true) :
    endpoints (pairToCross S x p).val={p.1.val,p.2.val} :=by
  simp only [pairToCross,endpoints_edgeOfDistinct]

/-- An unordered bichromatic edge is exactly one ordered zero/one pair. -/
def crossEdgeEquiv (n : ℕ) (S : Finset (Fin n)) (x : Fin n→Bool) :
    CrossEdge S x≃ColorIndex S x false×ColorIndex S x true where
  toFun :=crossToPair S x
  invFun :=pairToCross S x
  left_inv e :=by
    apply Subtype.ext
    apply endpoints_injective n
    rw [pairToCross_endpoints]
    by_cases h : x e.val.val.1=false
    · simp [crossToPair,h,endpoints]
    · simp [crossToPair,h,endpoints,Finset.pair_comm]
  right_inv p :=by
    by_cases h : p.1.val<p.2.val <;>
      simp [crossToPair,pairToCross,edgeOfDistinct,h,p.1.property.2,p.2.property.2]

 theorem crossEdge_card (n : ℕ) (S : Finset (Fin n)) (x : Fin n→Bool) :
    Fintype.card (CrossEdge S x)=
      (S.filter (fun i=>x i=false)).card*(S.filter (fun i=>x i=true)).card :=by
  classical
  rw [Fintype.card_congr (crossEdgeEquiv n S x),Fintype.card_prod]
  congr 1 <;> rw [Fintype.card_subtype] <;> congr 1 <;> ext i <;> simp

noncomputable def edgeEnergy {n : ℕ} (x : Fin n→Bool) (S : Finset (Fin n)) : ℝ :=by
  classical
  exact ∑e : Edge n,if endpoints e⊆S then (sign x e.val.1-sign x e.val.2)^2 else 0

 theorem edgeEnergy_eq (n : ℕ) (S : Finset (Fin n)) (x : Fin n→Bool) :
    edgeEnergy x S=4*((S.filter (fun i=>x i=false)).card:ℝ)*
      ((S.filter (fun i=>x i=true)).card:ℝ) :=by
  classical
  have hp (e : Edge n) :
      (if endpoints e⊆S then (sign x e.val.1-sign x e.val.2)^2 else 0)=
      if endpoints e⊆S ∧x e.val.1≠x e.val.2 then (4:ℝ) else 0 :=by
    by_cases h : endpoints e⊆S
    · cases hu : x e.val.1 <;> cases hv : x e.val.2 <;> norm_num [h,hu,hv,sign]
    · simp [h]
  unfold edgeEnergy
  simp_rw [hp]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [←Fintype.card_subtype (fun e : Edge n=>endpoints e⊆S ∧x e.val.1≠x e.val.2)]
  rw [crossEdge_card]
  push_cast
  ring

#print axioms crossEdgeEquiv
#print axioms edgeEnergy_eq
end AiMath.Quantum.Hamming
