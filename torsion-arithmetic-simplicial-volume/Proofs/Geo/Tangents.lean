module

public import Proofs.Geo.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! From determinants above every threshold to a sum of singular values. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p h l : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

open Real

def excess (t x : ℝ) := log (max 1 (x/t))

def tangent (y x : ℝ) := y * (1 + log x - log y)

lemma tangent_self (x : ℝ) : tangent x x = x := by simp [tangent]

lemma tangent_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) : tangent y x ≤ x := by
  rcases hy.eq_or_lt with rfl|hy
  · simpa [tangent] using hx.le
  have t := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at t
  change y * _ ≤ _
  rw [mul_comm,←le_div_iff₀ hy]
  linarith

lemma break_point {y b : ℝ} (hy : 0 ≤ y) (h : y < b) :
    ∃ t : ℝ, 0 < t ∧ y ≤ t ∧ t ≤ b ∧ ∀ x : ℝ, 0 < x →
      tangent y x + (b-y) * excess t x = max (tangent y x) (tangent b x) := by
  let t := exp ((b*log b - y*log y)/(b-y)-1)
  have ht := exp_pos ((b*log b - y*log y)/(b-y)-1)
  have hb := hy.trans_lt h
  have d (x : ℝ) : (b-y)*(log x-log t) = tangent b x - tangent y x := by
    unfold tangent t
    rw [log_exp]
    field_simp [(sub_pos.mpr h).ne']
    ring
  refine ⟨t,ht,?_,?_,?_⟩
  · rcases hy.eq_or_lt with rfl|hy
    · exact ht.le
    rw [←log_le_log_iff hy ht,←sub_nonpos]
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr h)
    rw [d,tangent_self]
    exact sub_nonpos.mpr (tangent_le hy hb.le)
  · rw [←log_le_log_iff ht hb,←sub_nonneg,←mul_nonneg_iff_of_pos_left (sub_pos.mpr h),
      d,tangent_self]
    exact sub_nonneg.mpr (tangent_le hb hy)
  intro x hx
  rcases le_total x t with u|u
  · have g := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr h).le
      (sub_nonpos.mpr ((log_le_log_iff hx ht).mpr u))
    rw [d] at g
    rw [excess,max_eq_left ((div_le_one ht).mpr u),log_one,mul_zero,add_zero,max_eq_left (sub_nonpos.mp g)]
  have g := mul_nonneg (sub_pos.mpr h).le (sub_nonneg.mpr ((log_le_log_iff ht hx).mpr u))
  rw [d] at g
  rw [excess,max_eq_right ((one_le_div ht).mpr u),log_div hx.ne' ht.ne',d,
    max_eq_right (sub_nonneg.mp g)]
  ring

end CapVolume
