module

public import AiMath.QuantumHammingMatchingCount

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators

def colorSet {n : ℕ} (x : Fin n→Bool) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>x i=b)

def Colorful {n : ℕ} (x : Fin n→Bool) (M : Matching n) : Prop :=
  ∀e∈M.val,x e.val.1≠x e.val.2

 theorem sign_sub_ne_zero_iff {n : ℕ} (x : Fin n→Bool) (i k : Fin n) :
    sign x i-sign x k≠0↔x i≠x k := by
  cases hi : x i <;> cases hk : x k <;> norm_num [sign,hi,hk]

 theorem hWeight_ne_zero_iff {n : ℕ} (x : Fin n→Bool) (M : Matching n) :
    hWeight x M≠0↔Colorful x M := by
  unfold hWeight weight Colorful
  rw [Finset.prod_ne_zero_iff]
  simp_rw [sign_sub_ne_zero_iff]

 theorem hWeight_zero_of_not_colorful {n : ℕ} (x : Fin n→Bool) (M : Matching n)
    (h : ¬Colorful x M) : hWeight x M=0 := by
  by_contra hn
  exact h ((hWeight_ne_zero_iff x M).mp hn)

 theorem endpoints_color_card {n : ℕ} (x : Fin n→Bool) (e : Edge n) (b : Bool)
    (h : x e.val.1≠x e.val.2) : ((endpoints e).filter (fun i=>x i=b)).card=1 := by
  cases b <;> cases hu : x e.val.1 <;> cases hv : x e.val.2 <;>
    simp_all [endpoints,Finset.filter_insert,Finset.filter_singleton]

 theorem support_color_card {n : ℕ} (x : Fin n→Bool) (M : Matching n) (b : Bool)
    (hc : Colorful x M) : ((support M).filter (fun i=>x i=b)).card=M.val.card := by
  have hd : (M.val : Set (Edge n)).PairwiseDisjoint
      (fun e=>(endpoints e).filter (fun i=>x i=b)) := by
    intro e he f hf hne
    exact (M.property he hf hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [support,Finset.filter_biUnion,Finset.card_biUnion hd]
  have he (e : Edge n) (he : e∈M.val) :
      ((endpoints e).filter (fun i=>x i=b)).card=1 :=endpoints_color_card x e b (hc e he)
  simp only [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

 theorem residual_color_card {n : ℕ} (x : Fin n→Bool) (M : Matching n) (b : Bool)
    (hc : Colorful x M) :
    ((residual M).filter (fun i=>x i=b)).card=(colorSet x b).card-M.val.card := by
  have hsub : (support M).filter (fun i=>x i=b)⊆colorSet x b := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have heq : ((residual M).filter (fun i=>x i=b))=
      colorSet x b\(support M).filter (fun i=>x i=b) :=by
    ext i
    simp only [residual,colorSet,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hn,hb⟩
      exact ⟨hb,fun h=>hn h.1⟩
    · rintro ⟨hb,hn⟩
      exact ⟨fun h=>hn ⟨h,hb⟩,hb⟩
  rw [heq,Finset.card_sdiff_of_subset hsub,support_color_card x M b hc]

/-- Canonicalize an edge; the type does not depend on the input colors. -/
def edgeOfDistinct {n : ℕ} (u v : Fin n) (hne : u≠v) : Edge n :=
  if h : u<v then ⟨(u,v),h⟩ else ⟨(v,u),by change v<u; omega⟩

@[simp] theorem endpoints_edgeOfDistinct {n : ℕ} (u v : Fin n) (hne : u≠v) :
    endpoints (edgeOfDistinct u v hne)={u,v} := by
  by_cases h : u<v <;> simp [edgeOfDistinct,h,endpoints,Finset.pair_comm]

 theorem endpoints_injective (n : ℕ) : Function.Injective (@endpoints n) := by
  intro e f hef
  have hu : e.val.1∈endpoints f :=hef ▸ (by simp [endpoints] : e.val.1∈endpoints e)
  have hv : e.val.2∈endpoints f :=hef ▸ (by simp [endpoints] : e.val.2∈endpoints e)
  simp only [endpoints,Finset.mem_insert,Finset.mem_singleton] at hu hv
  apply Subtype.ext
  apply Prod.ext
  · rcases hu with hu|hu <;> rcases hv with hv|hv <;> have he:=e.property <;> have hf:=f.property <;> omega
  · rcases hu with hu|hu <;> rcases hv with hv|hv <;> have he:=e.property <;> have hf:=f.property <;> omega

#print axioms support_color_card
#print axioms residual_color_card
#print axioms hWeight_ne_zero_iff
end AiMath.Quantum.Hamming
