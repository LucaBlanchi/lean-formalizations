module

public import Proofs.BiasCoordinates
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

structure Box (a γ p t : ℝ) : Prop extends Interior γ p t where
  positive : 0 < a
  gle : a ≤ γ
  gc' : a ≤ 1-γ
  ple : a ≤ p
  qc : a ≤ 1-p
  lle : a ≤ left γ p t
  rle : a ≤ right γ p t
  tle : t ≤ a⁻¹

def magnitude (γ p t : ℝ) := t + (left γ p t)⁻¹ + (right γ p t)⁻¹

theorem uniform_box (hd : 0 < δ) (R : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ γ p ρ y : ℝ, γ ∈ Set.Icc δ (1-δ) →
      p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark γ p ρ y → Box a γ p (time γ p y) := by
  let f (x : Params) := magnitude x.1 x.2.1 (time x.1 x.2.1 x.2.2.2)
  have hc : ContinuousOn f (relevant δ R) := by
    refine continuousOn_of_forall_continuousAt ?_
    rintro ⟨g,u,r,e⟩ ⟨⟨hg,hp,hr,he⟩,hb⟩
    have hg0 := hd.trans_le hg.1
    have hg1 := hg.2.trans_lt (by linarith : 1-δ < 1)
    have hp0 := hd.trans_le hp.1
    have hp1 := hp.2.trans_lt (by linarith : 1-δ < 1)
    have hr0 := (half_pos hd).trans_le hr.1
    have h := closed_benchmark hg0 hp0 hp1 hr0 he hb
    have h1 := (coordinates hg0 hg1 hp0 hp1 hr0 h).1
    have h2 := sub_pos.mpr (h.2.2.1.trans hg1)
    have hl := h1.l.ne'
    have ht := h1.r.ne'
    unfold f magnitude
    unfold left right at *
    unfold time at *
    fun_prop (disch := simp only; first | assumption | positivity)
  obtain ⟨M,hM⟩ := (compact_relevant δ R).bddAbove_image hc
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨min δ B⁻¹,by positivity,(min_le_right ..).trans (inv_le_one_of_one_le₀ (le_max_right ..)),?_⟩
  intro γ p ρ y hg hp hr hb
  have hg0 := hd.trans_le hg.1
  have hg1 := hg.2.trans_lt (by linarith : 1-δ < 1)
  have h := (coordinates hg0 hg1 (hd.trans_le hp.1) (hp.2.trans_lt (by linarith))
    (hd.trans_le hr.1) hb).1
  have hs : (γ,p,ρ,y) ∈ relevant δ R := by
    refine ⟨⟨hg,hp,⟨by linarith [hr.1],hr.2⟩,hb.1,hb.2.1.le⟩,?_⟩
    have he := hb.2.2.2
    field_simp at he
    change γ*y*(1-p*y) = ρ*(γ-p*y)*(1-y)
    linarith only [he]
  have hu : magnitude γ p (time γ p y) ≤ B :=
    (hM ⟨(γ,p,ρ,y),hs,rfl⟩).trans (le_max_left ..)
  unfold magnitude at hu
  have ht := h.pos
  have hl := inv_pos.mpr h.l
  have hr' := inv_pos.mpr h.r
  refine ⟨h,by positivity,(min_le_left ..).trans hg.1,(min_le_left ..).trans (by linarith [hg.2]),
    (min_le_left ..).trans hp.1,(min_le_left ..).trans (by linarith [hp.2]),?_,?_,?_⟩
  · exact (min_le_right ..).trans ((inv_le_comm₀ hB h.l).mpr (by linarith))
  · exact (min_le_right ..).trans ((inv_le_comm₀ hB h.r).mpr (by linarith))
  exact (le_inv_comm₀ ht (by positivity)).mpr ((min_le_right ..).trans
    ((inv_le_inv₀ hB ht).mpr (by linarith)))

namespace Box
variable (h : Box a γ p t)
include h
theorem le : a ≤ 1 := h.gle.trans h.gc.le
theorem weight_le : weight γ p t ≤ 1-a := by
  rw [weight_factor]
  have hl : 0 ≤ 1-left γ p t := by
    rw [left,sub_sub_cancel]
    exact (mul_pos (mul_pos (sub_pos.mpr h.gc) h.prob) h.pos).le
  exact (mul_le_of_le_one_right hl (sub_le_self _ h.r.le)).trans (sub_le_sub_left h.lle _)
end Box

end Bias

end ManovaMoments
