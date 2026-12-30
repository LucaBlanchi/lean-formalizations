module

public import Proofs.HaarGuard
public import Proofs.HaarRay
public import Proofs.HaarScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

variable {m n k : ℕ} [Nonempty (Fin n)] {e : OrthonormalBasis (Fin n) ℝ E} {T : Rot E}
  {F : Matrix (Fin (finrank ℝ B)) (Fin n) ℂ} {ε δ : ℝ}

theorem sample (h : Good (coords e) B γ ε a b c k T)
    (hf : Normalized F (raw e B T)) (hd : 0 ≤ δ)
    (hl : (1-δ)*γ+(1+δ)*r ≤ a) (hu : b ≤ (1+δ)*(γ-r)) (hr : ε ≤ r) (hr' : r<γ)
    {S : Finset (Fin n)} (hs : T ∉ outside (coords e S) B a b) :
    bitsOf S ∈ Sampling.success F δ := by
  apply success_of_quadratic _ _ hd
  intro x hx
  have he (i) : squared (fun j => raw e B T j i) ∈ Set.Icc (γ-ε) (γ+ε) := by
    have hh := raw_entry e B T i i
    rw [diag_gram,real_inner_self_eq_norm_sq,Complex.ofReal_inj] at hh
    rw [hh]
    exact diagonal_bounds h i
  obtain ⟨z,hz,hz',hx₁,hx₂⟩ := scale hf (sub_pos.mpr (hr.trans_lt hr')) he hx
  have hh := raw_quadratic hs hz
  rw [hz']
  exact safe hd hl hu hr (sum_nonneg fun _ _ => sq_nonneg _) hx₁ hx₂ hh.1 hh.2

theorem chance (h : Good (coords e) B γ ε a b c k T)
    (hf : Normalized F (raw e B T)) (hd : 0 ≤ δ)
    (hl : (1-δ)*γ+(1+δ)*r ≤ a) (hu : b ≤ (1+δ)*(γ-r)) (hr : ε ≤ r) (hr' : r<γ)
    (s : ℝ) :
    Sampling.chance s (some k) (Sampling.success F δ)ᶜ ≤ Real.exp (-c*n) := by
  rw [Sampling.chance,ConvexLaw.meanN,mul_div_cancel₀ _ (by positivity)]
  refine le_trans ?_ h.2
  simp only [ave]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun S _ => ?_
  by_cases hs : T ∈ outside (coords e S) B a b
  · rw [weight,Set.indicator_of_mem hs,Set.indicator]
    split <;> simp
  rw [Set.indicator_of_notMem (show bitsOf S ∉ (Sampling.success F δ)ᶜ from
    fun hh => hh (sample h hf hd hl hu hr hr' hs))]
  exact weight_nonneg ..


end Haar

end ManovaMoments
