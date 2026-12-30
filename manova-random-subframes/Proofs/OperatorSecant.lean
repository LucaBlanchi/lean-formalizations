module

public import Proofs.OperatorRational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

theorem Simple.secant (hf : Simple f) (ht : 0 ≤ t) (h : t ≤ s) (hd : 0 < d) :
    d*(f s - f t) ≤ (s-t)*(f (s+d)-f s) := by
  induction hf with
  | affine a b => linarith
  | @kernel c ρ hc hr =>
    have hs := ht.trans h
    have hh := sub_nonneg.mpr h
    unfold ConvexLaw.kernel
    field_simp
    nlinarith only [show 0 ≤ c*ρ^2*d*(s-t)*(s+d-t) by
      have := sub_nonneg.mpr (h.trans (le_add_of_nonneg_right hd.le));positivity]
  | add _ _ h1 h2 => linarith
  | congr _ he h1 =>
    have hs := ht.trans h
    rwa [←he _ hs,←he _ ht,←he _ (by positivity)]

theorem secant_close {g : ℝ → ℝ} (hg : Simple g) (ht : 0 ≤ t) (h : t ≤ s) (hd : 0 < d)
    (hs : s ≤ t+d) {ε : ℝ} (he : 0 < ε) (h1 : f t - ε ≤ f s) (h2 : f (s+d) ≤ f s + ε)
    (h3 : f s - ε ≤ g s) (h4 : g (s+d) ≤ f (s+d)) : f t - 4*ε ≤ g t := by
  have hh := hg.secant ht h hd
  have ha := mul_le_mul_of_nonneg_left (show g (s+d)-g s ≤ 2*ε by linarith)
    (sub_nonneg.mpr h)
  have hb := mul_le_mul_of_nonneg_right (show s-t ≤ d by linarith) (by positivity : 0 ≤ 2*ε)
  have hc : g s - g t ≤ 2*ε := le_of_mul_le_mul_left ((hh.trans ha).trans hb) hd
  linarith

end Operator

end ManovaMoments
