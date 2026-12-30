module

public import Proofs.BiasBox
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

def radius (a : ℝ) := a^3/8

def tube (a : ℝ) : Set ℂ := {z | ∃ r ∈ Set.Icc (0:ℝ) 1, ‖z-r‖ < radius a}

def track (p t s : ℝ) := t*((1-p)/(1-s))

def scale (γ : ℝ) := 2*γ*(1-γ)

def coin (s : ℝ) (d : Bool) := if d then 1-s else -s

def tiltBit (γ s : ℝ) (u : ℂ) (d : Bool) :=
  ((2*γ-1:ℝ):ℂ) + (scale γ:ℂ)*u*bit s d

theorem coin_cast (s : ℝ) (d : Bool) : (coin s d:ℂ) = bit s d := by cases d <;> simp [coin,bit]

theorem scale_bounds (hg : Density γ) : 0 ≤ scale γ ∧ scale γ ≤ 1 := by
  refine ⟨mul_nonneg (by linarith [hg.1]) (sub_nonneg.mpr hg.2),?_⟩
  unfold scale;nlinarith [sq_nonneg (γ-1/2)]

theorem tube_norm (ha : 0 < a) (ha' : a ≤ 1) (hz : z ∈ tube a) :
    ‖z‖ ≤ 1+a/8 ∧ ‖z‖ ≤ 2 := by
  obtain ⟨r,⟨hr,hr'⟩,hz'⟩ := hz
  have hh := norm_le_norm_sub_add z (r:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hh
  have he : a^3 ≤ a := by simpa using pow_le_pow_of_le_one ha.le ha' (by decide : 1 ≤ 3)
  unfold radius at hz'
  constructor <;> linarith

namespace Box
variable (h : Box a γ p t)
include h

theorem weight_complex (hz : z ∈ tube a) : ‖z^2*(weight γ p t:ℂ)‖ ≤ 1-a/2 := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.w.le]
  have ⟨h0,h1⟩ := tube_norm h.positive h.le hz
  have h2 : ‖z‖^2 ≤ 1+a/2 := by
    linarith only [h.positive,pow_le_pow_left₀ (norm_nonneg _) h0 2,
      mul_nonneg h.positive.le (sub_nonneg.mpr h.le)]
  calc
    _ ≤ (1+a/2)*weight γ p t := mul_le_mul_of_nonneg_right h2 h.w.le
    _ ≤ _ := by linarith only [h.weight_le,mul_le_mul_of_nonneg_left h.x.le h.positive.le]

theorem range (hs : s ∈ Set.Icc 0 p) : 0 ≤ track p t s ∧ track p t s ≤ t ∧
    track p t s * (1-s) = t*(1-p) := by
  have hp := sub_pos.mpr h.q
  have hq := sub_pos.mpr (hs.2.trans_lt h.q)
  exact ⟨mul_nonneg h.pos.le (div_pos hp hq).le,
    mul_le_of_le_one_right h.pos.le ((div_le_one hq).mpr (by linarith [hs.2])),
    by rw [track,mul_assoc,div_mul_cancel₀ _ hq.ne']⟩

theorem real_tilt (hs : s ∈ Set.Icc 0 p) {r : ℝ} (hr : r ∈ Set.Icc 0 1) (d : Bool) :
    |2*γ-1 + scale γ * (track p t s*r) * coin s d| ≤ 1-2*a^2 := by
  obtain ⟨h0,h1,h2⟩ := h.range hs
  have hl : -t*p ≤ (track p t s*r)*coin s d := by
    cases d
    · simp only [coin,Bool.false_eq_true,ite_false,mul_neg,neg_mul,neg_le_neg_iff]
      exact mul_le_mul ((mul_le_of_le_one_right h0 hr.2).trans h1) hs.2 hs.1 h.pos.le
    rw [neg_mul]
    exact (neg_nonpos.mpr (mul_nonneg h.pos.le h.prob.le) : -(t*p) ≤ 0) |>.trans
      (mul_nonneg (mul_nonneg h0 hr.1) (sub_nonneg.mpr (hs.2.trans h.q.le)))
  have hu : (track p t s*r)*coin s d ≤ t*(1-p) := by
    cases d
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 hr.1) (neg_nonpos.mpr hs.1)).trans
        (mul_nonneg h.pos.le (sub_nonneg.mpr h.q.le))
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h0 hr.2)
      (sub_nonneg.mpr (hs.2.trans h.q.le))).trans_eq h2
  have hh := (scale_bounds ⟨h.g.le,h.gc.le⟩).1
  have hx := mul_le_mul h.gle h.lle h.positive.le h.g.le
  have hy := mul_le_mul h.gc' h.rle h.positive.le (sub_nonneg.mpr h.gc.le)
  have hc := mul_le_mul_of_nonneg_left hl hh
  have hd := mul_le_mul_of_nonneg_left hu hh
  unfold scale left right at *
  exact abs_le.mpr ⟨by linarith only [hc,hx],by linarith only [hd,hy]⟩

theorem tilt_bound (hs : s ∈ Set.Icc 0 p) (hz : z ∈ tube a) (d : Bool) :
    ‖tiltBit γ s (track p t s*z) d‖ ≤ 1-a^2 := by
  obtain ⟨r,hr,hz⟩ := hz
  let v := 2*γ-1 + scale γ*(track p t s*r)*coin s d
  have he : tiltBit γ s (track p t s*z) d =
      (v:ℂ)+(scale γ:ℂ)*track p t s*(z-r)*coin s d := by
    simp only [tiltBit,v,Complex.ofReal_add,Complex.ofReal_mul,←coin_cast]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h1 := h.real_tilt hs hr d
  have h2 : |coin s d| ≤ 1 := by
    have := hs.2.trans h.q.le
    cases d <;> simp only [coin,Bool.false_eq_true,ite_false,ite_true,abs_le] <;> constructor <;>
      linarith [hs.1]
  obtain ⟨ht,ht',_⟩ := h.range hs
  have hh := scale_bounds ⟨h.g.le,h.gc.le⟩
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hh.1]
  have ha := h.positive
  have h3 : scale γ*track p t s*‖z-r‖*|coin s d| ≤ 1*a⁻¹*(a^3/8)*1 :=
    mul_le_mul (mul_le_mul (mul_le_mul hh.2 (ht'.trans h.tle) ht zero_le_one)
      hz.le (norm_nonneg _) (by positivity)) h2 (abs_nonneg _) (by positivity)
  have h4 : 1*a⁻¹*(a^3/8)*1 ≤ a^2 := by field_simp;linarith [sq_nonneg a]
  exact (add_le_add h1 (h3.trans h4)).trans (by linarith)
end Box

end Bias

end ManovaMoments
