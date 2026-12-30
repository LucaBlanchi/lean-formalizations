module

public import Proofs.Numerals
public import Proofs.PaleyFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

attribute [local instance] twoAtLeastTwo threeAtLeastTwo twentyOneAtLeastTwo in
def D' (s x : ℝ) :=
  39*u x^38/21*(u x^2*(u x-x)+coeff*s*x^3) +
    u x^39*(2*u x/21*(u x-x)+u x^2*(1/21-1)+coeff*s*(3*x^2))

theorem D_deriv (s x : ℝ) : HasDerivAt (D s) (D' s x) x := by
  have h := hasDerivAt_id' x
  have h1 : HasDerivAt u (1/21) x := (h.div_const _).const_add _
  convert! (h1.pow 39).mul (((h1.pow 2).mul (h1.sub h)).add
    ((h.pow 3).const_mul (coeff*s))) using 1
  norm_num [D',Pi.pow_apply]
  ring

attribute [local instance] twoAtLeastTwo in
def B (m : Option ℕ) (s x : ℝ) := Bias.rational m x + x/2 - Real.log (D s x)/2
attribute [local instance] twoAtLeastTwo in
def B' (m : Option ℕ) (s x : ℝ) := Bias.slopeTerm m x + 1/2 - (D' s x/D s x)/2

theorem B_deriv (m : Option ℕ) (hs : 0 ≤ s) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt (B m s) (B' m s x) x := by
  exact ((Bias.rational_deriv m hx.2).add ((hasDerivAt_id' x).div_const 2)).sub
    (((D_deriv s x).log (D_pos hs ⟨hx.1,hx.2.le⟩).ne').div_const 2)

def finiteSlope (m : Option ℕ) (s n x : ℝ) :=
  Bias.slopeTerm m x - (-(shrink n x)⁻¹ + D' s (amplify n x) / D s (amplify n x) *
    (shrink n x ^ 2)⁻¹) / 2

theorem finite_deriv (m : Option ℕ) {n : ℝ} (hn : 0 < n) (hx : x < 1)
    (hu : 0 < shrink n x) (hd : 0 < D s (amplify n x)) :
    HasDerivAt (finiteLog m s n) (finiteSlope m s n x) x := by
  have h := hasDerivAt_id' x
  have hh : HasDerivAt (shrink n) (-(1/n)) x := (h.div_const n).const_sub 1
  have hm : HasDerivAt (amplify n) ((shrink n x ^ 2)⁻¹) x := by
    convert! h.div hh hu.ne' using 1
    rw [one_mul,show shrink n x-x * -(1/n)=1 by unfold shrink;ring,one_div]
  have hg := ((D_deriv s _).log hd.ne').comp x hm
  convert! (Bias.rational_deriv m hx).sub
    ((((hh.log hu.ne').const_mul n).add hg).div_const 2) using 1
  unfold finiteSlope
  field_simp

theorem slope_formula {l : ℕ} {w : Sample l} (hw : supplied w)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hu : 0 < shrink (orderAt l) x) (hd : 0 < D s (amplify (orderAt l) x)) (m : Option ℕ) :
    deriv (Bias.logBias m (w.Q s)) x = finiteSlope m s (orderAt l) x := by
  have hn : (0:ℝ) < orderAt l := by exact_mod_cast (Nat.zero_lt_of_lt (order_large l))
  apply HasDerivAt.deriv
  apply (finite_deriv m hn hx.2 hu hd).congr_of_eventuallyEq
  have hc : ContinuousAt (shrink (orderAt l)) x := by unfold shrink;fun_prop
  have ht : ContinuousAt (amplify (orderAt l)) x := continuousAt_id.div hc hu.ne'
  have hg : ContinuousAt (fun y => D s (amplify (orderAt l) y)) x := by unfold D u;fun_prop
  filter_upwards [lt_mem_nhds hx.1,hc.eventually (lt_mem_nhds hu),hg.eventually (lt_mem_nhds hd)]
    with y hy hy' hy''
  exact log_formula hw hs hy.le hy' hy'' m


end Paley

end ManovaMoments
