module

public import Proofs.BiasTaylor
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

open Metric
variable {F : ℕ → ℂ → ℂ} {c : ℂ}

def Vanish (F : ℕ → ℂ → ℂ) (c : ℂ) :=
  ∀ j, Tendsto (fun n => coeff (F n) c j) atTop (𝓝 0)

def Family (F : ℕ → ℂ → ℂ) (a C : ℝ) :=
  ∀ n z, z ∈ tube a → DifferentiableAt ℂ (F n) z ∧ ‖F n z‖ ≤ C

theorem Vanish.disk (h : Vanish F c) (hr : 0 < R)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (closedBall c R)) (hb : ∀ n z, z ∈ sphere c R → ‖F n z‖ ≤ C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall c (R/2), ‖F n z‖ ≤ ε := by
  let f (n j : ℕ) := ‖coeff (F n) c j‖*(R/2)^j
  have ht : Tendsto (fun n => ∑' j, f n j) atTop (𝓝 0) := by
    have hu := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left C
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => 0) hu
      (fun j => by simpa [f] using (h j).norm.mul_const ((R/2)^j))
      (Eventually.of_forall fun n j => by
        rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity : 0 ≤ f n j)]
        exact disk_bound (hf n) hr (hb n) j)
  exact (ht.eventually (gt_mem_nhds he)).mono fun n hn z hz =>
    (small_disk (hf n) hr (hb n) hz).trans (le_of_lt hn)

theorem subdisk {c w : ℂ} (hw : dist w c ≤ R/4) :
    closedBall w (R/4) ⊆ closedBall c (R/2) := by
  intro z hz
  exact mem_closedBall.mpr ((dist_triangle z w c).trans (by linarith [mem_closedBall.mp hz]))

theorem Vanish.recentre (h : Vanish F c) (hr : 0 < R)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (closedBall c R)) (hb : ∀ n z, z ∈ sphere c R → ‖F n z‖ ≤ C)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ closedBall c (R/4), ‖coeff (F n) w j‖ < ε := by
  filter_upwards [h.disk hr hf hb (by positivity : 0 < (ε/2)*(R/4)^j)] with n hn
  intro w hw
  have hu := subdisk (mem_closedBall.mp hw)
  have hc := (hf n).mono (hu.trans (closedBall_subset_closedBall (half_le_self hr.le)))
  apply lt_of_le_of_lt (cauchy_coeff (by positivity : 0 < R/4) hc
    (fun z hz => hn z (hu (sphere_subset_closedBall hz))) j)
  rw [mul_div_cancel_right₀ _ (by positivity)]
  exact half_lt_self he

theorem Family.walk (h : Family F a C) (ha : 0 < a) (hv : Vanish F 0)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Set.Icc (0:ℝ) 1, ‖coeff (F n) (r:ℂ) j‖ < ε := by
  let R := radius a / 2
  have hr : 0 < R := by unfold R radius;positivity
  have hh (r : ℝ) (hr' : r ∈ Set.Icc (0:ℝ) 1) (hv' : Vanish F (r:ℂ)) (k : ℕ)
      {d : ℝ} (hd : 0 < d) :
      ∀ᶠ n in atTop, ∀ w ∈ closedBall (r:ℂ) (R/4), ‖coeff (F n) w k‖ < d := by
    have hs : closedBall (r:ℂ) R ⊆ tube a := by
      intro z hz
      exact ⟨r,hr',(mem_closedBall_iff_norm.mp hz).trans_lt (by unfold R at *;linarith)⟩
    exact hv'.recentre hr (fun n z hz => (h n z (hs hz)).1.differentiableWithinAt)
      (fun n z hz => (h n z (hs (sphere_subset_closedBall hz))).2) k hd
  have hex (k : ℕ) :
      (∀ r ∈ Set.Icc (0:ℝ) 1, r ≤ k*(R/4) → Vanish F (r:ℂ)) ∧
      (∀ᶠ n in atTop, ∀ r ∈ Set.Icc (0:ℝ) 1, r ≤ k*(R/4) → ‖coeff (F n) (r:ℂ) j‖ < ε) := by
    induction k with
    | zero =>
      have hz (r : ℝ) (h0 : r ∈ Set.Icc (0:ℝ) 1) (h1 : r ≤ (↑(0:ℕ):ℝ)*(R/4)) : r = 0 :=
        le_antisymm (by simpa using h1) h0.1
      refine ⟨fun r h0 h1 => by rw [hz r h0 h1,Complex.ofReal_zero];exact hv,?_⟩
      filter_upwards [(hv j).norm.eventually (gt_mem_nhds (by simpa using he : ‖(0:ℂ)‖ < ε))]
        with n hn
      intro r h0 h1;rw [hz r h0 h1,Complex.ofReal_zero];exact hn
    | succ k ih =>
      let c := min 1 (k*(R/4))
      have hc : c ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold c;positivity,min_le_left ..⟩
      have hv' := ih.1 c hc (min_le_right ..)
      have hd (r : ℝ) (h0 : r ∈ Set.Icc (0:ℝ) 1) (h1 : r ≤ (↑(k+1:ℕ):ℝ)*(R/4))
          (h2 : ¬r ≤ k*(R/4)) : (r:ℂ) ∈ closedBall (c:ℂ) (R/4) := by
        rw [mem_closedBall_iff_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          show c = k*(R/4) from min_eq_right (by linarith [h0.2]),abs_of_pos (by linarith)]
        rw [Nat.cast_succ] at h1
        linarith
      constructor
      · intro r h0 h1
        by_cases h2 : r ≤ k*(R/4)
        · exact ih.1 r h0 h2
        intro l
        refine Metric.tendsto_nhds.mpr fun d hd' => ?_
        filter_upwards [hh c hc hv' l hd'] with n hn
        rw [dist_zero_right];exact hn _ (hd r h0 h1 h2)
      filter_upwards [ih.2,hh c hc hv' j he] with n hn hn'
      intro r h0 h1
      by_cases h2 : r ≤ k*(R/4)
      · exact hn r h0 h2
      exact hn' _ (hd r h0 h1 h2)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(R/4))
  exact (hex k).2.mono fun n hn r hr' => hn r hr'
    (hr'.2.trans ((div_lt_iff₀ (by positivity)).mp hk).le)

theorem real_tube (ha : 0 < a) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : (r:ℂ) ∈ tube a := by
  refine ⟨r,hr,?_⟩
  rw [sub_self,norm_zero,radius];positivity

theorem Family.scale_bound (h : Family F a C) (ha : 0 < a) (hv : Vanish F 0)
    (hz : ∀ n, F n 0 = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Set.Icc (0:ℝ) 1, ‖F n (r:ℂ)‖ ≤ ε*r := by
  filter_upwards [h.walk ha hv 1 he] with n hn
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ => F n r) (deriv (F n) ↑x) (Set.Icc (0:ℝ) 1) x :=
    (h n x (real_tube ha hx)).1.hasDerivAt.comp_ofReal.hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) : ‖deriv (F n) ↑x‖ ≤ ε := by
    simpa [coeff,iteratedDeriv_one] using (hn x ⟨hx.1,hx.2.le⟩).le
  simpa only [Complex.ofReal_zero,hz,sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' hd hb

end Bias

end ManovaMoments
