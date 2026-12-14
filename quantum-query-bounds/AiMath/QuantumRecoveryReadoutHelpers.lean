module

public import AiMath.QuantumRecoveryColors
public import AiMath.QuantumHammingReadoutBindError
public import AiMath.QuantumHammingReadoutPadding
public import Mathlib.Data.Fin.Embedding

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity
open AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

 theorem recovery_readout_mass_classical {n d T : ℕ} [NeZero d]
    {W X : Type*} [Fintype W] (A : ReadoutAlgorithm n d W X T)
    (x : Cube n) (P : X→ Prop) [hP : DecidablePred P] :
    readoutMass A x P=∑p,@ite ℝ (P (A.readout p)) (Classical.propDecidable _)
      (Complex.normSq ((A.finalState x).ofLp p)) 0 := by
  unfold readoutMass
  apply Finset.sum_congr rfl
  intro p hp
  exact @ite_cond_congr ℝ (P (A.readout p)) (P (A.readout p))
    (hP (A.readout p)) (Classical.propDecidable _) _ _ rfl

 theorem recovery_readout_exact_failure {n d T : ℕ} [NeZero d]
    {W X : Type*} [Fintype W] [DecidableEq X]
    (A : ReadoutAlgorithm n d W X T) (f : Cube n→ X) (hA : A.ComputesExactly f)
    (x : Cube n) : readoutMass A x (fun y=>y≠f x)=0 := by
  unfold readoutMass
  apply Finset.sum_eq_zero
  intro p hp
  by_cases h : A.readout p=f x
  · simp [h]
  · rw [if_pos h,hA x p h,Complex.normSq_zero]

 theorem recovery_readout_mass_mono {n d T : ℕ} [NeZero d] {W X : Type*} [Fintype W]
    (A : ReadoutAlgorithm n d W X T) (x : Cube n) (P Q : X→ Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀y,P y→ Q y) : readoutMass A x P≤readoutMass A x Q := by
  unfold readoutMass
  apply Finset.sum_le_sum
  intro p hp
  by_cases hP:P (A.readout p)
  · simp only [hP,hPQ _ hP,ite_true]
    exact le_rfl
  · simp only [hP,ite_false]
    split_ifs <;> simp [Complex.normSq_nonneg]

 theorem recovery_readout_map_failure {n d T : ℕ} [NeZero d]
    {W X Y : Type*} [Fintype W] [DecidableEq X] [DecidableEq Y]
    (A : ReadoutAlgorithm n d W X T) (x : Cube n) (g : X→ Y)
    (target : X) (expected : Y) (hg : g target=expected) :
    readoutMass (A.map g) x (fun y=>y≠expected)≤readoutMass A x (fun a=>a≠target) := by
  change readoutMass A x (fun a=>g a≠expected)≤_
  apply recovery_readout_mass_mono
  intro a ha he
  subst a
  exact ha hg

/-- The already exact classical firstLabel can be bound to approximate children
under an input promise. The constructed program and its budget do not depend
on whether the promise holds. Only its error conclusion is conditional. -/
theorem recovery_bind_conditional {n T₁ T₂ : ℕ} [NeZero n]
    {X₁ X₂ W₁ : Type} [Fintype X₁] [Fintype W₁] [DecidableEq X₁] [DecidableEq X₂]
    (A₁ : ReadoutAlgorithm n 2 W₁ X₁ T₁) (firstLabel : Cube n→ X₁)
    (hprefix : A₁.ComputesExactly firstLabel)
    (W₂ : X₁→ Type) [∀a,Fintype (W₂ a)]
    (A₂ : ∀a,ReadoutAlgorithm n 2 (W₂ a) X₂ T₂)
    (Promise : Cube n→ Prop) (target : Cube n→ X₂) {ε : ℝ} (hε : 0≤ε)
    (hchild : ∀x,Promise x→ readoutMass (A₂ (firstLabel x)) x (fun y=>y≠target x)≤ε) :
    ∃ (W : Type) (_ : Fintype W) (B : ReadoutAlgorithm n 2 W X₂ (T₁+T₂)),
      ∀x,Promise x→ readoutMass B x (fun y=>y≠target x)≤ε := by
  classical
  obtain ⟨W,hW,B,hB⟩ := readout_bind_mass_exists A₁ W₂ A₂
  refine ⟨W,hW,B,?_⟩
  intro x hx
  rw [hB x (fun y=>y≠target x)]
  have hnorm : (∑p,Complex.normSq ((A₁.finalState x).ofLp p))≤1 := by
    apply le_of_eq
    simp only [Complex.normSq_eq_norm_sq]
    rw [←EuclideanSpace.norm_sq_eq,A₁.norm_finalState]
    norm_num
  have hbad : (∑p∈@Finset.filter (Fin n×ZMod 2×W₁)
      (fun p=>¬A₁.readout p=firstLabel x) (fun p=>Classical.propDecidable _) Finset.univ,
      Complex.normSq ((A₁.finalState x).ofLp p))≤0 := by
    rw [Finset.sum_filter]
    have he := recovery_readout_exact_failure A₁ firstLabel hprefix x
    have hc := recovery_readout_mass_classical A₁ x (fun y=>y≠firstLabel x)
    exact le_of_eq (hc.symm.trans he)
  have h := finite_error_mixture_bound (ε₁:=0)
    (fun p:Fin n×ZMod 2×W₁=>Complex.normSq ((A₁.finalState x).ofLp p))
    (fun p=>readoutMass (A₂ (A₁.readout p)) x (fun y=>y≠target x))
    (fun p=>A₁.readout p=firstLabel x)
    (fun p=>Complex.normSq_nonneg _) hnorm hε
    (by
      convert hbad using 1
      apply Finset.sum_congr
      · ext p
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      · intro p hp
        rfl)
    (fun p hp=>by rw [hp]; exact hchild x hx)
    (fun p _=>readoutMass_le_one (A₂ (A₁.readout p)) x _)
  simpa only [zero_add] using h

 theorem recovery_majority_prefix {n r K : ℕ} (route : Fin r↪Fin n)
    (hk : 2*K+1≤r) :
    ReadoutComputableInMod 2
      (fun x:Cube n=>recoveryMajority (x∘(Fin.castLEEmb hk).trans route)) (2*K+1) := by
  letI : NeZero (2*K+1) := ⟨by omega⟩
  exact (readoutComputableInMod_full (n:=2*K+1) recoveryMajority).subinstance
    ((Fin.castLEEmb hk).trans route)

 theorem recovery_readall_count {n r : ℕ} (hr : 0<r) (route : Fin r↪Fin n) :
    ReadoutComputableInMod 2 (fun x:Cube n=>(recoveryColor (x∘route) true).card) r := by
  letI : NeZero r := ⟨by omega⟩
  exact (readoutComputableInMod_full (n:=r) (fun x=>(recoveryColor x true).card)).subinstance route

#print axioms recovery_bind_conditional
#print axioms recovery_majority_prefix
#print axioms recovery_readall_count
end AiMath.Quantum
