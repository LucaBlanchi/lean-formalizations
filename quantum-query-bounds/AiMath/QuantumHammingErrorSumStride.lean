module

public import AiMath.QuantumHammingErrorSummation
public import AiMath.QuantumHammingErrorIntegral

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
noncomputable section

theorem sum_even_le_all (f : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ j<2*N, 0 ≤ f j) :
    (∑ k∈Finset.range N, f (2*k)) ≤ ∑ j∈Finset.range (2*N), f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hi := ih (fun j hj => hpos j (by omega))
    have ho := hpos (2*N+1) (by omega)
    rw [Finset.sum_range_succ]
    have he : 2*(N+1)=2*N+1+1 := by omega
    rw [he,Finset.sum_range_succ,Finset.sum_range_succ]
    linarith

theorem uniformErrorEnvelope_width_antitone {eff ell d delta : ℝ}
    (heff : 0 < eff) (heffell : eff ≤ ell) (hd : 0 ≤ d) (hdelta : 0 < delta) :
    uniformErrorEnvelope ell d delta ≤ uniformErrorEnvelope eff d delta := by
  have hell : 0 < ell := heff.trans_le heffell
  unfold uniformErrorEnvelope
  gcongr

/-- Bound every actual two-step block by a larger nonnegative unit-step
sum. The lower endpoint is s-2N, with no suppressed shift by two. -/
theorem weightedError_even_sum {ell d s : ℝ} (N : ℕ)
    (hell : 0 < ell) (hd : 0 ≤ d) (hstop : 2 ≤ s-((2*N:ℕ):ℝ)) :
    (∑ k∈Finset.range N, remainingSpeed d (s-((2*k:ℕ):ℝ))*
      uniformErrorEnvelope ell d (inverseRemainingTime d (s-((2*k:ℕ):ℝ)))) ≤
      2*(uniformErrorPotential ell d (inverseRemainingTime d s)-
        uniformErrorPotential ell d (inverseRemainingTime d (s-((2*N:ℕ):ℝ)))) := by
  let f := fun j : ℕ => remainingSpeed d (s-(j:ℝ))*
    uniformErrorEnvelope ell d (inverseRemainingTime d (s-(j:ℝ)))
  have hpos : ∀ j<2*N, 0 ≤ f j := by
    intro j hj
    have hjR : (j:ℝ) ≤ ((2*N:ℕ):ℝ) := by exact_mod_cast Nat.le_of_lt hj
    have hs : 0 < s-(j:ℝ) := by linarith
    exact mul_nonneg (remainingSpeed_pos hs).le
      (uniformErrorEnvelope_pos hell hd (inverseRemainingTime_pos hd hs)).le
  exact (sum_even_le_all f N hpos).trans (weightedError_sum (2*N) hell hd hstop)

theorem weightedError_even_weaken_width {eff ell d s : ℝ} (N : ℕ)
    (heff : 0 < eff) (heffell : eff ≤ ell) (hd : 0 ≤ d)
    (hstop : 2 ≤ s-((2*N:ℕ):ℝ)) :
    (∑ k∈Finset.range N, remainingSpeed d (s-((2*k:ℕ):ℝ))*
      uniformErrorEnvelope ell d (inverseRemainingTime d (s-((2*k:ℕ):ℝ)))) ≤
      2*(uniformErrorPotential eff d (inverseRemainingTime d s)-
        uniformErrorPotential eff d (inverseRemainingTime d (s-((2*N:ℕ):ℝ)))) := by
  refine (Finset.sum_le_sum (g:=fun k => remainingSpeed d (s-((2*k:ℕ):ℝ))*
    uniformErrorEnvelope eff d (inverseRemainingTime d (s-((2*k:ℕ):ℝ)))) ?_).trans
      (weightedError_even_sum N heff hd hstop)
  intro k hk
  have hkN := Finset.mem_range.mp hk
  have hkR : ((2*k:ℕ):ℝ) ≤ ((2*N:ℕ):ℝ) := by exact_mod_cast (show 2*k ≤ 2*N by omega)
  have hs : 0 < s-((2*k:ℕ):ℝ) := by linarith
  exact mul_le_mul_of_nonneg_left
    (uniformErrorEnvelope_width_antitone heff heffell hd (inverseRemainingTime_pos hd hs))
    (remainingSpeed_pos hs).le

theorem weightedError_even_integral_bound {eff ell d s n : ℝ} (N : ℕ)
    (heff : 1 ≤ eff) (heffell : eff ≤ ell) (hd : 0 ≤ d)
    (hstop : 2 ≤ s-((2*N:ℕ):ℝ))
    (ha : 1 ≤ inverseRemainingTime d (s-((2*N:ℕ):ℝ)))
    (hbn : inverseRemainingTime d s ≤ n)
    (hclear : eff^2/(d+eff) ≤ inverseRemainingTime d (s-((2*N:ℕ):ℝ))) :
    (∑ k∈Finset.range N, remainingSpeed d (s-((2*k:ℕ):ℝ))*
      uniformErrorEnvelope ell d (inverseRemainingTime d (s-((2*k:ℕ):ℝ)))) ≤
      2*(n/eff^3+Real.log n/eff+4*d^2/eff^4+4*d/eff^2+4/eff) := by
  have hep : 0 < eff := by linarith
  have has : 0 < s-((2*N:ℕ):ℝ) := by linarith
  have hab := inverseRemainingTime_mono (d:=d) has.le
    (sub_le_self s (by positivity : (0:ℝ) ≤ ((2*N:ℕ):ℝ)))
  have ha0 : 0 < inverseRemainingTime d (s-((2*N:ℕ):ℝ)) := by linarith
  have hw := weightedError_even_weaken_width N hep heffell hd hstop
  have hi := integral_uniformErrorEnvelope_bound heff hd ha hab hbn hclear
  rw [integral_uniformErrorEnvelope hep ha0 hab] at hi
  linarith

#print axioms weightedError_even_sum
#print axioms weightedError_even_integral_bound
end
end AiMath.Quantum.Hamming
