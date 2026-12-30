module

public import Proofs.PaleySlope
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

theorem difference (s t x : ℝ) :
    D t x-D s x=u x^39*coeff*(t-s)*x^3 := by unfold D;ring

theorem derivative_difference (s t x : ℝ) :
    D' t x*D s x - D' s x*D t x =
      u x^78*coeff*(t-s)*x^2*(2*u x*(u x-x)+u x^2) := by
  have he : 3*u x^2*(u x-x) -
      x*(2*u x/21*(u x-x)+u x^2*(1/21-1)) = 2*u x*(u x-x)+u x^2 := by
    unfold u;ring
  rw [←he,D',D',D,D]
  ring

theorem monotone_B (m : Option ℕ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    StrictAntiOn (fun s => B m s x) (Set.Icc (0:ℝ) 1) := by
  intro s hs t _ hst
  have he : D s x<D t x := by
    rw [←sub_pos,difference]
    have := u_pos hx.1.le
    have := coeff_pos
    have := sub_pos.mpr hst
    have := hx.1
    positivity
  exact sub_lt_sub_left (div_lt_div_of_pos_right (Real.log_lt_log
    (D_pos hs.1 (Set.Ioo_subset_Icc_self hx)) he) two_pos) _

theorem monotone_B' (m : Option ℕ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    StrictAntiOn (fun s => B' m s x) (Set.Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  have he : D' s x/D s x<D' t x/D t x := by
    rw [div_lt_div_iff₀ (D_pos hs.1 (Set.Ioo_subset_Icc_self hx))
      (D_pos ht.1 (Set.Ioo_subset_Icc_self hx)),←sub_pos,derivative_difference]
    have := u_pos hx.1.le
    have := coeff_pos
    have := sub_pos.mpr hst
    have := hx.1
    have : 0 < u x-x := by unfold u;linarith [hx.2]
    positivity
  exact sub_lt_sub_left (div_lt_div_of_pos_right he two_pos) _

theorem continuous_B (m : Option ℕ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousOn (fun s => B m s x) (Set.Icc (0:ℝ) 1) := by
  intro s hs
  have hd : D s x ≠ 0 := (D_pos hs.1 (Set.Ioo_subset_Icc_self hx)).ne'
  apply ContinuousAt.continuousWithinAt
  have hh : ContinuousAt (fun t => D t x) s := by unfold D;fun_prop
  exact continuousAt_const.sub ((hh.log hd).div_const 2)

theorem continuous_B' (m : Option ℕ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousOn (fun s => B' m s x) (Set.Icc (0:ℝ) 1) := by
  intro s hs
  have hd : D s x ≠ 0 := (D_pos hs.1 (Set.Ioo_subset_Icc_self hx)).ne'
  apply ContinuousAt.continuousWithinAt
  have hh : ContinuousAt (fun t => D t x) s := by unfold D;fun_prop
  have hg : ContinuousAt (fun t => D' t x) s := by unfold D';fun_prop
  exact continuousAt_const.sub ((hg.div hh hd).div_const 2)


end Paley

end ManovaMoments
