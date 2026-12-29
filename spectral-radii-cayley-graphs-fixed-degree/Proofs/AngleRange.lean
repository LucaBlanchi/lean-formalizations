module
public import Proofs.PathMode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

open scoped Real Topology

theorem boundary_window {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc u v,
      sin (z*angle n z)/sin ((2+z)*angle n z) ∈ Icc a b := by
  let q := (a+b)/2
  have pq : 0 < q := by unfold q;linarith
  have lq : q < 1 := by unfold q;linarith
  let u := 2*q/(1-q)
  have pu : 0 < u := by unfold u;exact div_pos (by positivity) (by linarith)
  let F (p : ℝ × ℝ) := p.1 * sinc (p.1*p.2) / ((2+p.1) * sinc ((2+p.1)*p.2))
  have hf : ContinuousAt F (u,0) := by
    refine ContinuousAt.div (continuous_fst.mul (continuous_sinc.comp
      (continuous_fst.mul continuous_snd))).continuousAt
      ((continuous_const.add continuous_fst).mul (continuous_sinc.comp
      ((continuous_const.add continuous_fst).mul continuous_snd))).continuousAt ?_
    simp only [mul_zero,sinc_zero,mul_one]
    linarith
  have eq : F (u,0) = q := by
    simp only [F,mul_zero,sinc_zero,mul_one]
    rw [div_eq_iff (by linarith : 2+u ≠ 0)]
    unfold u
    field_simp [show 1-q ≠ 0 by linarith]
    ring
  have ne : F (u,0) ∈ Ioo a b := by rw [eq];unfold q;constructor <;> linarith
  obtain ⟨δ,pδ,hδ⟩ := Metric.mem_nhds_iff.mp
    (hf.preimage_mem_nhds (isOpen_Ioo.mem_nhds ne))
  refine ⟨u,u+δ/2,pu,by linarith,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (π/δ))]
    with n hn
  rintro z ⟨hz,hz'⟩
  have pz : 0 < z := by linarith
  have pt : 0 < angle n z := by unfold angle;positivity
  have lt : angle n z < δ := by
    unfold angle
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ pδ] at hn
    nlinarith
  have he : (z,angle n z) ∈ Metric.ball (u,(0:ℝ)) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  have hv : F (z,angle n z) ∈ Ioo a b := hδ he
  simp only [F,sinc_of_ne_zero (show z * angle n z ≠ 0 by positivity),
    sinc_of_ne_zero (show (2+z)*angle n z ≠ 0 by positivity)] at hv
  have mul (x y : ℝ) (px : 0 < x) : x*(y/(x*angle n z)) = y/angle n z := by
    field_simp
  rw [mul _ _ pz,mul (2+z) _ (by positivity),div_div_div_cancel_right₀ pt.ne'] at hv
  exact Ioo_subset_Icc_self hv

end Rotor
end
end SpectralRadii.Walk
