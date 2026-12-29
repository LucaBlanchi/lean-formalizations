module

public import Proofs.DiagFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u p e s : ℝ}

def burden (Z : Mat ι) (e : ℝ) (b : Bits ι) := offFourth Z + defect Z e b
def charge (P : Mat ι) (s u e : ℝ) (b : Bits ι) :=
  offSpeed P s u e b + ∑ i, diagSpeed P s u e b i
def ceilingRate (u : ℝ) := 3+2*u+33*u^2+9*u^4
def parcel (P : Mat ι) (p u e s : ℝ) (b : Bits ι) :=
  burden (Y P (runU p u e s) b) (runE p u e s) b

namespace Projection
variable (h : Projection P) (hs : s ≤ p) (hr : Strand p u e)
include h hs hr

theorem parcel_deriv (b : Bits ι) :
    HasDerivAt (fun x => parcel P p u e x b) (charge P s (runU p u e s) (runE p u e s) b) s := by
  let U := runU p u e
  let X := runE p u e
  have hc (i j : ι) :
      HasDerivAt (fun x => edgeCost (Y P (U x) b) i j) (edgeSpeed P s (U s) (X s) b i j) s := by
    unfold edgeCost edgeSpeed
    by_cases hij : i=j
    · simp only [hij,ite_true];exact hasDerivAt_const _ _
    simp only [ite_eq_right hij]
    have ht := (h.evolve_entry hs hr b i j).norm_sq.pow 2
    convert ht using 1
    · funext x;rw [Pi.pow_apply];unfold U; ring
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,U,X,tangent4]
    ring
  have hd (i : ι) : HasDerivAt (fun x => diagTerm (Y P (U x) b) (X x) b i)
      (diagSpeed P s (U s) (X s) b i) s := by
    unfold diagTerm diagSpeed dormant
    cases b i
    · have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.evolve_entry hs hr b i i)
      have ht := (he.sub (hr.e_deriv hs)).pow 2
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at ht
      exact ht
    · exact hasDerivAt_const s 0
  exact (HasDerivAt.fun_sum (u:=univ) (A:=fun i x => ∑ j, edgeCost (Y P (U x) b) i j)
    (A':=fun i => ∑ j, edgeSpeed P s (U s) (X s) b i j)
    (fun i _ => HasDerivAt.fun_sum fun j _ => hc i j)).add
    (HasDerivAt.fun_sum fun i _ => hd i)

theorem parcel_bound (b : Bits ι) :
    (1-s)*charge P s (runU p u e s) (runE p u e s) b + updates (parcel P p u e s) b ≤
      ceilingRate u * parcel P p u e s b := by
  let t := runU p u e s
  let x := runE p u e s
  let Z := Y P t b
  have hu : 0 ≤ t := (hr.u_range hs).1.le
  have hu' : t ≤ u := (hr.u_range hs).2
  have he : 0 ≤ x := (hr.e_range hs).1.le
  have he' : x ≤ 1 := (hr.e_range hs).2.le
  have hb := h.off_flow hu he (hs.trans_lt hr.hq) b
  have hv := h.diag_flow hu he he' (hs.trans_lt hr.hq) b
  have hh : updates (parcel P p u e s) b =
      updates (fun c => offFourth (Y P t c)) b + updates (fun c => defect (Y P t c) x c) b := by
    rw [updates,updates,updates,←sum_add_distrib]
    apply sum_congr rfl;intro k _; unfold parcel burden x t;ring
  have h1 : 2+3*jumpCost t+t^2 ≤ ceilingRate u := by
    unfold jumpCost ceilingRate
    linarith [pow_le_pow_left₀ hu hu' 2,pow_le_pow_left₀ hu hu' 4,sq_nonneg t,show 0 ≤ t^4 by positivity]
  have h2 : diagBudget t + t^4 + 2*t^4 ≤ ceilingRate u := by
    unfold diagBudget ceilingRate
    linarith [pow_le_pow_left₀ hu hu' 2,pow_le_pow_left₀ hu hu' 4,sq_nonneg t,show 0 ≤ t^4 by positivity]
  rw [hh]
  change (1-s)*(offSpeed P s t x b + ∑ i, diagSpeed P s t x b i)+ _ ≤
    ceilingRate u * (offFourth Z+defect Z x b)
  unfold Z
  linarith only [hb,hv,mul_le_mul_of_nonneg_right h1 (offFourth_pos (Y P t b)),
    mul_le_mul_of_nonneg_right h2 (defect_pos (Y P t b) x b)]

end Projection
end ManovaMoments
