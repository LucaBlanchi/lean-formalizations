module

public import AiMath.QuantumRecoverySkip

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

/-- The large-estimated-bias branch uses the very same actual cleanup on the
whole input. Its program and query cap do not assume that the estimate is good;
only the success assertion uses the estimate and skip inequalities. -/
theorem coarse_skip_readout_fixed {n : ℕ} (anchor : Fin n) (J : ℕ)
    (s α bhat : ℝ) (hs : 0≤s) (hα : 0<α) (hscale : (n:ℝ)=s^3)
    (hlarge : 8/α≤s) (hsmall : recoveryCost J*Real.sqrt α≤1/4) :
    ∃ (W : Type) (_ : Fintype W) (T : ℕ) (B : ReadoutAlgorithm n 2 W ℕ T),
      (T:ℝ)≤(n:ℝ)/4+recoveryCost J ∧
      ∀x:Cube n,
        |bhat-(((recoveryColor x false).card:ℝ)-(recoveryColor x true).card)|≤4*s^2→
        (1-α)*(n:ℝ)≤|bhat|+4*s^2→
        readoutMass B x (fun y=>y≠(recoveryColor x true).card)≤(1/8:ℝ)^J := by
  let route : Fin n↪Fin n :=Function.Embedding.refl _
  obtain ⟨W,hW,T,B,hT,hB⟩:=exact_count_readout_fixed anchor route
    ((n:ℝ)*Real.sqrt α) (by positivity) J
  refine ⟨W,hW,T,B,?_,fun x hgood hskip=>?_⟩
  · exact hT.trans (skip_cleanup_cap (le_trans (by norm_num : (0:ℝ)≤3) (recoveryCost_ge_three J)) (Nat.cast_nonneg n) hsmall)
  · apply hB x
    change ((recoveryColor x false).card:ℝ)*(recoveryColor x true).card≤_
    have hsum : ((recoveryColor x false).card:ℝ)+(recoveryColor x true).card=(n:ℝ) :=
      by exact_mod_cast recovery_color_total x
    exact coarse_skip_product_bound hs hα hscale hsum hlarge hgood hskip

#print axioms coarse_skip_readout_fixed
end AiMath.Quantum
