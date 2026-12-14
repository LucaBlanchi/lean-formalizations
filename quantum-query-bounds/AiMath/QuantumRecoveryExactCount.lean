module

public import AiMath.QuantumRecoveryCost

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

/-- The promise concerns only correctness, never the number of queries. -/
def recoveryProductPromise {r : ℕ} (x : Cube r) (h : ℝ) : Prop :=
  ((recoveryColor x false).card:ℝ)*((recoveryColor x true).card:ℝ)≤h^2

/-- Exact counting under a product promise, with a fixed failure parameter J.
Every branch is budgeted: empty input, homogeneous input, read-all, and sparse
recovery. The algorithm itself never tests the mathematical promise. -/
theorem exact_count_readout_fixed {n r : ℕ} (anchor : Fin n)
    (route : Fin r↪Fin n) (h : ℝ) (hh : 0≤h) (J : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (T : ℕ) (B : ReadoutAlgorithm n 2 W ℕ T),
      (T:ℝ)≤recoveryCost J*(h+1) ∧
      ∀x:Cube n,recoveryProductPromise (x∘route) h→
        readoutMass B x (fun y=>y≠(recoveryColor (x∘route) true).card)≤(1/8:ℝ)^J := by
  classical
  letI : NeZero n := ⟨by have ha:=anchor.isLt; omega⟩
  have heasy:=recovery_easy_total_cost J hh
  have hfail0 : (0:ℝ)≤(1/8:ℝ)^J := by positivity
  by_cases hr0:r=0
  · subst r
    obtain ⟨W,hW,B,hB⟩ := recovery_empty_readout anchor
    letI : Fintype W := hW
    refine ⟨W,hW,0,B,?_,?_⟩
    · have hC:=recoveryCost_ge_three J
      have hp:=mul_nonneg (by linarith : 0≤recoveryCost J) (by linarith : 0≤h+1)
      simpa using hp
    · intro x hx
      have ht : (recoveryColor (x∘route) true).card=0 := by simp [recoveryColor]
      rw [ht,recovery_readout_exact_failure B (fun _=>0) hB x]
      exact hfail0
  · have hr : 0<r := Nat.pos_of_ne_zero hr0
    let K := recoveryThreshold r h
    have hminor (x:Cube n) (hx:recoveryProductPromise (x∘route) h) :
        min (recoveryColor (x∘route) false).card (recoveryColor (x∘route) true).card≤K :=
      recovery_minority_le_threshold hr (recovery_color_total (x∘route)) hx
    by_cases hK:K=0
    · obtain ⟨W,hW,B,hB⟩ := recovery_zero_threshold_readout hr route
      letI : Fintype W := hW
      refine ⟨W,hW,1,B,?_,?_⟩
      · norm_num only [Nat.cast_one]
        linarith
      · intro x hx
        have hm : min (recoveryColor (x∘route) false).card (recoveryColor (x∘route) true).card=0 := by
          have hhmin:=hminor x hx
          rw [hK] at hhmin
          omega
        have ht:=recovery_zero_minority_count hr (x∘route) hm
        rw [←ht]
        exact (recovery_readout_exact_failure B _ hB x).le.trans hfail0
    · by_cases hlarge:r≤2*K
      · obtain ⟨W,hW,B,hB⟩ := recovery_readall_count hr route
        letI : Fintype W := hW
        refine ⟨W,hW,r,B,?_,?_⟩
        · have hb:=recovery_readall_cost hr hh hlarge
          linarith
        · intro x hx
          exact (recovery_readout_exact_failure B _ hB x).le.trans hfail0
      · have hs : 2*K<r := by omega
        have hk : 2*K+1≤r := by omega
        let firstLabel : Cube n→ Bool := fun x=>recoveryMajority (x∘(Fin.castLEEmb hk).trans route)
        obtain ⟨W₁,hW₁,A₁,hA₁⟩ := recovery_majority_prefix route hk
        letI : Fintype W₁ := hW₁
        choose W₂ hW₂ A₂ hA₂ using
          (fun b:Bool=>recovery_count_child_exists anchor hr route K J b)
        letI : ∀b,Fintype (W₂ b) := hW₂
        have hchild (x:Cube n) (hx:recoveryProductPromise (x∘route) h) :
            readoutMass (A₂ (firstLabel x)) x
              (fun y=>y≠(recoveryColor (x∘route) true).card)≤(1/8:ℝ)^J := by
          apply hA₂ (firstLabel x) x
          exact recovery_majority_minority (Fin.castLEEmb hk) (x∘route) (hminor x hx)
        obtain ⟨W,hW,B,hB⟩ := recovery_bind_conditional A₁ firstLabel hA₁ W₂ A₂
          (fun x=>recoveryProductPromise (x∘route) h)
          (fun x=>(recoveryColor (x∘route) true).card) hfail0 hchild
        refine ⟨W,hW,2*K+1+recoveryChildBudget r K J,B,?_,hB⟩
        exact recovery_sparse_total_cost J hr hh (Nat.pos_of_ne_zero hK) hs

/-- Arbitrarily small fixed error with O_delta(h+1) queries, uniformly in the
residual length and with no false promise-dependent resource bound. -/
theorem exact_count_readout_error {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀(n r:ℕ)(anchor:Fin n)(route:Fin r↪Fin n)(h:ℝ),0≤h→
      ∃ (W : Type) (_ : Fintype W) (T:ℕ) (B:ReadoutAlgorithm n 2 W ℕ T),
        (T:ℝ)≤C*(h+1) ∧ ∀x:Cube n,recoveryProductPromise (x∘route) h→
          readoutMass B x (fun y=>y≠(recoveryColor (x∘route) true).card)≤δ := by
  obtain ⟨J,hJ⟩:=exists_pow_lt_of_lt_one hδ (by norm_num : (1/8:ℝ)<1)
  refine ⟨recoveryCost J,le_trans (by norm_num : (0:ℝ)≤3) (recoveryCost_ge_three J),?_⟩
  intro n r anchor route h hh
  obtain ⟨W,hW,T,B,hT,hB⟩:=exact_count_readout_fixed anchor route h hh J
  exact ⟨W,hW,T,B,hT,fun x hx=>(hB x hx).trans hJ.le⟩

#print axioms exact_count_readout_fixed
#print axioms exact_count_readout_error
end AiMath.Quantum
