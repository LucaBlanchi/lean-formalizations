module

public import Proofs.Cup
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

/-- Complex projective n-space modeled by orthogonal rank-one projections. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

def proj (v : Vec n) : Vec n →L[ℂ] Vec n :=
  (⟪v,v⟫_ℂ)⁻¹ • ((innerSL ℂ v).smulRight v)

abbrev Space (n : ℕ) := {P : Vec n →L[ℂ] Vec n // ∃ v, v ≠ 0 ∧ proj v = P}


abbrev singular (n : ℕ) := TopCat.toSSet.obj (TopCat.of (Space n))

def ratio (v w : Vec n) := (⟪w,w⟫_ℂ)⁻¹ * ⟪w,v⟫_ℂ

theorem proj_apply (v w : Vec n) : proj w v = ratio v w • w := by
  simp [proj, ratio, smul_smul]

theorem proj_self {v : Vec n} (h : v ≠ 0) : proj v v = v := by
  rw [proj_apply, ratio, inv_mul_cancel₀ (by rwa [ne_eq, inner_self_eq_zero]), one_smul]

theorem proj_scale {c : ℂ} (h : c ≠ 0) (v : Vec n) : proj (c • v) = proj v := by
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  have hi : ⟪v,v⟫_ℂ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  apply ContinuousLinearMap.ext
  intro x
  rw [proj_apply, proj_apply, smul_smul]
  congr 1
  unfold ratio
  rw [inner_smul_left, inner_smul_right, inner_smul_left]
  have hc : starRingEnd ℂ c ≠ 0 := by simpa using h
  field_simp

theorem proj_cont {T : Type*} [TopologicalSpace T] (f : T → Vec n) (hf : Continuous f)
    (hn : ∀ t, f t ≠ 0) : Continuous fun t => proj (f t) := by
  let L := ContinuousLinearMap.smulRightL ℂ (Vec n) (Vec n)
  have he : Continuous fun t => (⟪f t,f t⟫_ℂ)⁻¹ :=
    (hf.inner hf).inv₀ (fun t => by rw [ne_eq, inner_self_eq_zero]; exact hn t)
  exact he.smul ((L.continuous.comp ((innerSL ℂ).continuous.comp hf)).clm_apply hf)

theorem proj_ratio {v w : Vec n} (hv : v ≠ 0) (h : proj v = proj w) :
    ratio v w • w = v := by rw [← proj_apply, ← h, proj_self hv]

theorem proj_ratio_ne {v w : Vec n} (hv : v ≠ 0) (h : proj v = proj w) :
    ratio v w ≠ 0 := by
  intro he
  have hh := proj_ratio hv h
  rw [he, zero_smul] at hh
  exact hv hh.symm

def ray (v : Vec n) (h : v ≠ 0) : Space n := ⟨proj v, v, h, rfl⟩

end
end CapVolume.Projective
