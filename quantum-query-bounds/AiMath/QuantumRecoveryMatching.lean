module

public import AiMath.QuantumRecoveryExactCount
public import AiMath.QuantumHammingMatchingRoutes
public import AiMath.QuantumHammingRadialScalar

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

noncomputable def recoveryResidualEmbedding {n : ℕ} (M : Matching n) :
    Fin (residualCount M)↪Fin n := ⟨residualRoute M,residualRoute_injective M⟩

 theorem recovery_residual_color {n : ℕ} (M : Matching n) (x : Cube n) (b : Bool) :
    (recoveryColor (x∘recoveryResidualEmbedding M) b).card=
      ((Hamming.residual M).filter (fun i=>x i=b)).card := by
  classical
  refine Finset.card_bij (fun i _=>residualRoute M i) ?_ ?_ ?_
  · intro i hi
    have hc : x (residualRoute M i)=b := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨residualRoute_mem M i,hc⟩
  · intro i hi j hj hij
    exact residualRoute_injective M hij
  · intro j hj
    obtain ⟨i,hi⟩ := residualRoute_surjective M j (Finset.mem_filter.mp hj).1
    refine ⟨i,?_,hi⟩
    have hc := (Finset.mem_filter.mp hj).2
    rw [←hi] at hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩

/-- Each colorful removed pair contributes one bit of each color. -/
theorem recovery_color_count_colorful {n : ℕ} (M : Matching n) (x : Cube n) (b : Bool)
    (hC : Colorful x M) :
    M.val.card+(recoveryColor (x∘recoveryResidualEmbedding M) b).card=(colorSet x b).card := by
  have hle : M.val.card≤(colorSet x b).card := by
    rw [←support_color_card x M b hC]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  rw [recovery_residual_color,residual_color_card x M b hC]
  omega

 theorem recovery_residual_bias {n : ℕ} (M : Matching n) (x : Cube n) (hC : Colorful x M) :
    ((recoveryColor (x∘recoveryResidualEmbedding M) false).card:ℝ)-
      ((recoveryColor (x∘recoveryResidualEmbedding M) true).card:ℝ)=radialBias x := by
  have h0 := recovery_color_count_colorful M x false hC
  have h1 := recovery_color_count_colorful M x true hC
  have h0R : (M.val.card:ℝ)+(recoveryColor (x∘recoveryResidualEmbedding M) false).card=
      (colorSet x false).card := by exact_mod_cast h0
  have h1R : (M.val.card:ℝ)+(recoveryColor (x∘recoveryResidualEmbedding M) true).card=
      (colorSet x true).card := by exact_mod_cast h1
  unfold radialBias
  linarith

 theorem recovery_residual_product {n : ℕ} (M : Matching n) (x : Cube n) (hC : Colorful x M) :
    ((recoveryColor (x∘recoveryResidualEmbedding M) false).card:ℝ)*
      ((recoveryColor (x∘recoveryResidualEmbedding M) true).card:ℝ)=
      (((residualCount M:ℝ)^2)-(radialBias x)^2)/4 := by
  have hsum := recovery_color_total (x∘recoveryResidualEmbedding M)
  have hsumR : ((recoveryColor (x∘recoveryResidualEmbedding M) false).card:ℝ)+
      ((recoveryColor (x∘recoveryResidualEmbedding M) true).card:ℝ)=(residualCount M:ℝ) :=
    by exact_mod_cast hsum
  rw [←hsumR,←recovery_residual_bias M x hC]
  ring

 theorem recovery_residualCount {n : ℕ} (M : Matching n) :
    residualCount M=n-2*M.val.card := residualCount_layer (⟨M,rfl⟩ : Layer n M.val.card)

/-- This is exactly the event needed by the cleanup proof: structural
support of the quantum matching state plus the analytic product bound. -/
def matchingCleanupGood {n : ℕ} (x : Cube n) (M : Matching n) (h : ℝ) : Prop :=
  Colorful x M ∧ (((residualCount M:ℝ)^2)-(radialBias x)^2)/4≤h^2

 theorem matchingCleanupGood_product {n : ℕ} (x : Cube n) (M : Matching n) (h : ℝ)
    (hg : matchingCleanupGood x M h) :
    recoveryProductPromise (x∘recoveryResidualEmbedding M) h := by
  unfold recoveryProductPromise
  rw [recovery_residual_product M x hg.1]
  exact hg.2

/-- A measured matching can be cleaned up on every input. Only its error
estimate uses the good event; its normalized program and cap do not. -/
theorem matching_cleanup_padded_fixed {n : ℕ} (anchor : Fin n) (J : ℕ) (h : ℝ) (hh : 0≤h)
    (M : Matching n) :
    ∃ (W : Type) (_ : Fintype W)
      (B : ReadoutAlgorithm n 2 W ℕ (Nat.ceil (recoveryCost J*(h+1)))),
      ∀x:Cube n,matchingCleanupGood x M h→
        readoutMass B x (fun y=>y≠(colorSet x true).card)≤(1/8:ℝ)^J := by
  classical
  obtain ⟨W,hW,T,R,hT,hR⟩ := exact_count_readout_fixed anchor (recoveryResidualEmbedding M) h hh J
  letI : Fintype W := hW
  have hTceil : T≤Nat.ceil (recoveryCost J*(h+1)) := by
    have hTR := hT.trans (Nat.le_ceil (recoveryCost J*(h+1)))
    exact_mod_cast hTR
  let g : ℕ→ℕ := fun y=>M.val.card+y
  obtain ⟨W',hW',B,hpad⟩ := readout_pad_mass_exists
    (T':=Nat.ceil (recoveryCost J*(h+1))) (R.map g) hTceil
  refine ⟨W',hW',B,?_⟩
  intro x hg
  have hc : g (recoveryColor (x∘recoveryResidualEmbedding M) true).card=(colorSet x true).card :=
    recovery_color_count_colorful M x true hg.1
  rw [hpad]
  exact (recovery_readout_map_failure R x g _ _ hc).trans
    (hR x (matchingCleanupGood_product x M h hg))

#print axioms recovery_color_count_colorful
#print axioms recovery_residual_product
#print axioms matching_cleanup_padded_fixed
end AiMath.Quantum
