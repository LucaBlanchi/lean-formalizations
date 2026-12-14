module

public import AiMath.QuantumProbabilitySigns

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- The bijection keeps both raw independent bits in every disjoint pair. -/
def pairAssignmentsEquiv (ι : Type*) : ((ι × Bool) → Bool) ≃ (ι → Bool × Bool) where
  toFun w i := (w (i,false), w (i,true))
  invFun v p := if p.2 then (v p.1).2 else (v p.1).1
  left_inv w := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv v := by funext i; rfl

def swapPair {ι : Type*} (p : ι × Bool) : ι × Bool := (p.1,!p.2)

/-- Autocorrelation of a raw random sign function under pair swapping. -/
noncomputable def pairAutocorrelation {ι : Type*} [Fintype ι] (w : (ι × Bool) → Bool) : ℝ :=
  uniformAverage (fun p => fairSign (w p) * fairSign (w (swapPair p)))

theorem pairAutocorrelation_eq {ι : Type*} [Fintype ι]
    (w : (ι × Bool) → Bool) :
    pairAutocorrelation w = pairedSignSum (pairAssignmentsEquiv ι w) / (Fintype.card ι:ℝ) := by
  have hs : (∑ p : ι × Bool, fairSign (w p)*fairSign (w (swapPair p))) =
      2 * ∑ i, fairSign (w (i,false))*fairSign (w (i,true)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [swapPair]
    ring
  unfold pairAutocorrelation uniformAverage
  rw [hs]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  change 2 * (∑ i, fairSign (w (i,false))*fairSign (w (i,true))) / ((Fintype.card ι:ℝ)*2) =
    (∑ i, fairSign (w (i,false))*fairSign (w (i,true))) / (Fintype.card ι:ℝ)
  ring

/-- Finite Hoeffding estimate for the actual raw sign-function sample space. -/
theorem pairAutocorrelation_abs_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : (ι × Bool) → Bool => t≤|pairAutocorrelation w|) ≤
      2*Real.exp (-(Fintype.card ι:ℝ)*t^2/2) := by
  simp_rw [pairAutocorrelation_eq]
  rw [uniformProbability_equiv (pairAssignmentsEquiv ι) (fun v => t≤|pairedSignSum v / (Fintype.card ι:ℝ)|)]
  exact pairedSignAverage_abs_tail ht

/-- Arbitrary finite-domain autocorrelation, including XOR translations. -/
noncomputable def finiteAutocorrelation {Ω : Type*} [Fintype Ω] (τ : Ω → Ω) (w : Ω → Bool) : ℝ :=
  uniformAverage (fun x => fairSign (w x)*fairSign (w (τ x)))

/-- A proved pair coordinate system transfers the estimate to the original
sample space. No independence or MGF bound is assumed here. -/
theorem finiteAutocorrelation_abs_tail {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [Nonempty ι] (e : Ω ≃ ι × Bool) (τ : Ω → Ω)
    (he : ∀ x, e (τ x) = swapPair (e x)) {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : Ω → Bool => t≤|finiteAutocorrelation τ w|) ≤
      2*Real.exp (-(Fintype.card ι:ℝ)*t^2/2) := by
  let E := e.arrowCongr (Equiv.refl Bool)
  have heq (w : Ω → Bool) : finiteAutocorrelation τ w = pairAutocorrelation (E w) := by
    unfold finiteAutocorrelation pairAutocorrelation
    rw [← uniformAverage_equiv e]
    congr 1
    funext x
    have htau : e.symm (swapPair (e x)) = τ x := by rw [← he x]; simp
    simp [E, Equiv.arrowCongr_apply, htau]
  simp_rw [heq]
  rw [uniformProbability_equiv E (fun v => t≤|pairAutocorrelation v|)]
  exact pairAutocorrelation_abs_tail ht

/-- Union bound for any finite family of paired involutions. -/
theorem finiteAutocorrelation_family_tail {Ω ι ζ : Type*}
    [Fintype Ω] [Fintype ι] [Fintype ζ] [Nonempty ι]
    (τ : ζ → Ω → Ω) (e : ζ → Ω ≃ ι × Bool)
    (he : ∀ z x, e z (τ z x) = swapPair (e z x)) {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : Ω → Bool => ∃ z, t≤|finiteAutocorrelation (τ z) w|) ≤
      (Fintype.card ζ:ℝ) * (2*Real.exp (-(Fintype.card ι:ℝ)*t^2/2)) := by
  calc
    _ ≤ ∑ z, uniformProbability (fun w : Ω → Bool =>
        t≤|finiteAutocorrelation (τ z) w|) := uniformProbability_exists_le_sum _
    _ ≤ ∑ _z : ζ, 2*Real.exp (-(Fintype.card ι:ℝ)*t^2/2) := by
      apply Finset.sum_le_sum
      intro z _
      exact finiteAutocorrelation_abs_tail (e z) (τ z) (he z) ht
    _ = _ := by simp

#print axioms finiteAutocorrelation_abs_tail
end AiMath.Quantum
