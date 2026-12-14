module

public import AiMath.QuantumCube
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AiMath.Quantum
attribute [local instance] Classical.propDecidable

def recoveryColor {I : Type*} [Fintype I] (x : I→Bool) (b : Bool) : Finset I :=
  Finset.univ.filter (fun i=>x i=b)

def recoveryMajority {I : Type*} [Fintype I] (x : I→Bool) : Bool :=
  decide ((recoveryColor x false).card≤(recoveryColor x true).card)

 theorem recovery_color_total {r : ℕ} (x : Cube r) :
    (recoveryColor x false).card+(recoveryColor x true).card=r := by
  have h:=Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i:Fin r=>x i=false)
  have he : Finset.univ.filter (fun i:Fin r=>¬x i=false)=recoveryColor x true := by
    ext i; cases hx:x i <;> simp [recoveryColor,hx]
  rw [he] at h
  simpa only [recoveryColor,Finset.card_univ,Fintype.card_fin] using h

 theorem recovery_color_comp_le {I J : Type*} [Fintype I] [Fintype J]
    (route : I↪J) (x : J→Bool) (b : Bool) :
    (recoveryColor (x∘route) b).card≤(recoveryColor x b).card := by
  apply Finset.card_le_card_of_injOn route
  · intro i hi
    have hi' : i∈recoveryColor (x∘route) b := hi
    have hx : x (route i)=b := (Finset.mem_filter.mp hi').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  · intro i hi j hj h
    exact route.injective h

 theorem recovery_majority_counts {n0 n1 m0 m1 K : ℕ}
    (hs : m0+m1=2*K+1) (h0 : m0≤n0) (h1 : m1≤n1) (hmin : min n0 n1≤K) :
    (if m0≤m1 then n0 else n1)≤K := by
  split_ifs with h <;> omega

/-- Any 2K+1 distinct samples identify a color whose opposite has at most K
occurrences, provided the global minority has at most K occurrences. -/
theorem recovery_majority_minority {r K : ℕ} (route : Fin (2*K+1)↪Fin r) (x : Cube r)
    (hmin : min (recoveryColor x false).card (recoveryColor x true).card≤K) :
    (Finset.univ.filter (fun i:Fin r=>x i≠recoveryMajority (x∘route))).card≤K := by
  have h:=recovery_majority_counts (recovery_color_total (x∘route))
    (recovery_color_comp_le route x false) (recovery_color_comp_le route x true) hmin
  by_cases hm : (recoveryColor (x∘route) false).card≤(recoveryColor (x∘route) true).card
  · simp only [hm,ite_true] at h
    have hmj : recoveryMajority (x∘route)=true := by
      simp only [recoveryMajority,hm,decide_true]
    have he : Finset.univ.filter (fun i:Fin r=>x i≠recoveryMajority (x∘route))=
        recoveryColor x false := by
      ext i; cases hx:x i <;> simp [hmj,recoveryColor,hx]
    rw [he]
    exact h
  · simp only [hm,ite_false] at h
    have hmj : recoveryMajority (x∘route)=false := by
      simp only [recoveryMajority,hm,decide_false]
    have he : Finset.univ.filter (fun i:Fin r=>x i≠recoveryMajority (x∘route))=
        recoveryColor x true := by
      ext i; cases hx:x i <;> simp [hmj,recoveryColor,hx]
    rw [he]
    exact h

/-- The zero-threshold branch needs just one classical bit, not Grover. -/
theorem recovery_zero_minority_count {r : ℕ} (hr : 0<r) (x : Cube r)
    (hmin : min (recoveryColor x false).card (recoveryColor x true).card=0) :
    (if x ⟨0,hr⟩ then r else 0)=(recoveryColor x true).card := by
  have ht := recovery_color_total x
  cases hx : x ⟨0,hr⟩ with
  | false =>
    have hp : 0<(recoveryColor x false).card := Finset.card_pos.mpr
      ⟨⟨0,hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    simp only [hx,Bool.false_eq_true,ite_false]
    omega
  | true =>
    have hp : 0<(recoveryColor x true).card := Finset.card_pos.mpr
      ⟨⟨0,hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    simp only [hx,ite_true]
    omega

/-- Converting a complete minority set into the number of one bits. -/
theorem recovery_count_of_opposite {r : ℕ} (x : Cube r) (majority : Bool) :
    (if majority then r-(Finset.univ.filter (fun i:Fin r=>x i≠majority)).card
     else (Finset.univ.filter (fun i:Fin r=>x i≠majority)).card)=
      (recoveryColor x true).card := by
  have ht := recovery_color_total x
  cases majority with
  | false =>
    have he : Finset.univ.filter (fun i:Fin r=>x i≠false)=recoveryColor x true := by
      ext i; cases hx:x i <;> simp [recoveryColor,hx]
    simp only [Bool.false_eq_true,ite_false,he]
  | true =>
    have he : Finset.univ.filter (fun i:Fin r=>x i≠true)=recoveryColor x false := by
      ext i; cases hx:x i <;> simp [recoveryColor,hx]
    simp only [ite_true,he]
    omega

#print axioms recovery_majority_minority
end AiMath.Quantum
