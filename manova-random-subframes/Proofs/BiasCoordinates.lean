module

public import Proofs.OptimalReal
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

def time (γ p y : ℝ) := y/(γ*(1-p*y))
def left (γ p t : ℝ) := 1-(1-γ)*p*t
def right (γ p t : ℝ) := 1-γ*(1-p)*t
def weight (γ p t : ℝ) := p*(1-p)*γ*(1-γ)*t^2
def snr (γ p t : ℝ) := γ*t/(left γ p t*right γ p t)
def success (γ p t : ℝ) := γ*t/(1+γ*p*t)

theorem weight_factor (γ p t : ℝ) : weight γ p t = (1-left γ p t)*(1-right γ p t) := by
  unfold weight left right;ring

structure Interior (γ p t : ℝ) : Prop where
  g : 0 < γ
  gc : γ < 1
  prob : 0 < p
  q : p < 1
  pos : 0 < t
  l : 0 < left γ p t
  r : 0 < right γ p t

theorem coordinates (hg : 0 < γ) (hg' : γ < 1) (hp : 0 < p) (hq : p < 1)
    (hr : 0 < ρ) (hb : Benchmark γ p ρ y) :
    Interior γ p (time γ p y) ∧ snr γ p (time γ p y) = ρ ∧ success γ p (time γ p y) = y := by
  obtain ⟨hy,hy',hpy,he⟩ := hb
  have hh := sub_pos.mpr (hpy.trans hg')
  have hy0 : 0 < y := hy.lt_of_ne (by rintro rfl;simp at he;linarith)
  have hl : left γ p (time γ p y) = (γ-p*y)/(γ*(1-p*y)) := by
    unfold left time;field_simp;ring
  have hr' : right γ p (time γ p y) = (1-y)/(1-p*y) := by
    unfold right time;field_simp;ring
  have h1 := sub_pos.mpr hy'
  have h2 := sub_pos.mpr hpy
  refine ⟨⟨hg,hg',hp,hq,by unfold time;positivity,by rw [hl];positivity,
    by rw [hr'];positivity⟩,?_,?_⟩
  · rw [snr,hl,hr',time]
    rw [div_eq_iff (by positivity)]
    generalize hu : 1-p*y = u at hh he ⊢
    field_simp at he ⊢
    linarith only [he]
  have : 0 < time γ p y := by unfold time; positivity
  rw [success,div_eq_iff (by positivity),time]
  generalize hu : 1-p*y = u at hh ⊢
  field_simp;rw [←hu];ring

namespace Interior
variable (h : Interior γ p t)
include h

theorem w : 0 < weight γ p t := by
  have := h.prob
  have := h.g
  have := h.pos
  have := sub_pos.mpr h.q
  have := sub_pos.mpr h.gc
  unfold weight;positivity

theorem x : weight γ p t < 1 := by
  rw [weight_factor]
  have hl : 0 < 1-left γ p t := by
    rw [left,sub_sub_cancel]
    exact mul_pos (mul_pos (sub_pos.mpr h.gc) h.prob) h.pos
  exact (mul_lt_of_lt_one_right hl (sub_lt_self _ h.r)).trans (sub_lt_self _ h.l)

theorem path {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : Interior γ p (r*t) := by
  refine ⟨h.g,h.gc,h.prob,h.q,mul_pos hr h.pos,h.l.trans_le ?_,h.r.trans_le ?_⟩
  · unfold left
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.pos.le hr')
      (mul_nonneg (sub_nonneg.mpr h.gc.le) h.prob.le)) _
  unfold right
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.pos.le hr')
    (mul_nonneg h.g.le (sub_nonneg.mpr h.q.le))) _

theorem gamma_pos : 0 < 1+γ*p*t := by
  have := h.g
  have := h.prob
  have := h.pos
  positivity

theorem rate : 0 < snr γ p t := div_pos (mul_pos h.g h.pos) (mul_pos h.l h.r)

theorem factors :
    1-p*success γ p t = 1/(1+γ*p*t) ∧
    1-p*success γ p t/γ = left γ p t/(1+γ*p*t) ∧
    1-success γ p t = right γ p t/(1+γ*p*t) := by
  have h0 := h.gamma_pos
  have hg := h.g
  unfold success left right
  refine ⟨?_,?_,?_⟩ <;> rw [eq_div_iff h0.ne'] <;>
    generalize hy : 1+γ*p*t = v at * <;> field_simp <;> rw [←hy] <;> ring

theorem law : Benchmark γ p (snr γ p t) (success γ p t) := by
  obtain ⟨h1,h2,h3⟩ := h.factors
  have hg := h.g
  have hc := h.gamma_pos
  have hl := h.l
  have hr := h.r
  refine ⟨(div_pos (mul_pos h.g h.pos) hc).le,sub_pos.mp (h3.symm ▸ div_pos hr hc : 0 < 1-success γ p t),?_,?_⟩
  · apply (div_lt_one hg).mp
    exact sub_pos.mp (h2.symm ▸ div_pos hl hc : 0 < 1-p*success γ p t/γ)
  rw [h1,h2,h3,snr,success]
  field_simp
end Interior

end Bias

end ManovaMoments
