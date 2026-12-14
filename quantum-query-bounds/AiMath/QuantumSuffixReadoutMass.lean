module

public import AiMath.QuantumSuffixReadout

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
attribute [local instance] Classical.propDecidable
open PaperLib.QueryComplexity

/-- Exact Born probability for every readout event under a basis injection.
The output type and the event need not be finite. -/
theorem suffix_extend_event_mass {A B X : Type*} [Fintype A] [Fintype B]
    (j : A↪B) (out : A→X) (out' : B→X) (hout : ∀a,out' (j a)=out a)
    (ψ : EuclideanSpace ℂ A) (C : Set X) :
    (∑b,if out' b∈C then Complex.normSq
      ((AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp b) else 0)=
      ∑a,if out a∈C then Complex.normSq (ψ.ofLp a) else 0 := by
  classical
  let S : Finset B := Finset.univ.image j
  let g : B→ℝ := fun b=>if out' b∈C then
    Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp b) else 0
  change (∑b,g b)=_
  calc
    _ = ∑b∈S,g b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro b hb hnot
      have hr : b∉Set.range j := by
        rintro ⟨a,rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      dsimp only [g]
      rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hr]
      simp
    _ = ∑a,g (j a) := Finset.sum_image (fun _ _ _ _ h=>j.injective h)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      dsimp only [g]
      rw [hout,agz_extend_apply_emb]

 theorem suffixReadout_event_mass {n m : ℕ} {X : Type*} (anchor : Fin n)
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m)))
    (ψ : EuclideanSpace ℂ (QueryWorkspace n m)) (hψ : ‖ψ‖=1)
    (out : QueryWorkspace n m→X) (T : ℕ) (x : Cube n) (C : Set X) :
    (∑p,if (suffixReadoutAlgorithm anchor U ψ hψ out T).readout p∈C then
      Complex.normSq (((suffixReadoutAlgorithm anchor U ψ hψ out T).finalState x).ofLp p)
      else 0)=
      ∑p,if out p∈C then Complex.normSq ((suffixCanonicalRun U ψ x T).ofLp p) else 0 := by
  classical
  rw [suffixReadout_finalState]
  exact suffix_extend_event_mass (suffixModEmbedding anchor) out (fun p=>out p.2.2)
    (fun p=>rfl) (suffixCanonicalRun U ψ x T) C

#print axioms suffix_extend_event_mass
#print axioms suffixReadout_event_mass
end AiMath.Quantum
