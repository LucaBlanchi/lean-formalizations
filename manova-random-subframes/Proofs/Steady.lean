module

public import Proofs.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ ρ p e : ℝ} {P : Mat ι}

def steady (γ ρ e : ℝ) := e*γ/(ρ*(1-e))
def tightCost (γ p ρ e : ℝ) := projBudget p (ρ/γ) (steady γ ρ e)

theorem steady_pos (hg : 0 < γ) (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    0 ≤ steady γ ρ e := by
  have := hb.1
  have := sub_pos.mpr hb.2.1
  unfold steady; positivity

theorem steady_load (hg : 0 < γ) (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    load (ρ/γ) (steady γ ρ e) = e*γ/ρ := by
  have he := sub_pos.mpr hb.2.1
  have he' := steady_pos hg hr hb
  unfold load
  rw [div_eq_iff (by positivity)]
  unfold steady
  field_simp
  ring

theorem steady_flux (hg : 0 < γ) (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    flux p (ρ/γ) (steady γ ρ e) = γ := by
  have he := sub_pos.mpr hb.2.1
  rw [flux,volume,steady_load hg hr hb,steady]
  have h := hb.2.2.2
  field_simp at h ⊢
  linarith

theorem steady_lower [Nonempty ι] (h : Projection P) (hg : 0 < γ) (hr : 0 < ρ)
    (hp : 0 < p) (hq : p < 1) (hb : Benchmark γ p ρ e) (ht : rt P = γ*Fintype.card ι) :
    diagCost P γ + offFourth P ≤ tightCost γ p ρ e * Fintype.card ι *
      (erasure p (projScale P (ρ/γ)) - (1-e)) := by
  have hs := steady_flux hg hr hb
  have t := h.lower_projection (div_pos hr hg) hp hq (steady_pos hg hr hb) (by rwa [hs])
  rw [hs,steady_load hg hr hb,show ρ/γ*(e*γ/ρ)=e by field_simp] at t
  exact t

end ManovaMoments
