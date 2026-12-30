module
public import Proofs.Volume.Bundle

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open SemidirectProduct
abbrev u : F →* E := inl
lemma commute_twist (x : F) : meridian * u x = u (φ x) * meridian := by
  ext <;> simp [meridian,u]

lemma commutator_zero (r : F → ℝ) (hr : ∀ x y, r (x*y) = r x + r y) : r c = 0 := by
  have e := hr 1 1
  have s := hr a a⁻¹
  have t := hr b b⁻¹
  simp only [one_mul,mul_inv_cancel] at e s t
  rw [c,hr,hr,hr]
  linarith

lemma straighten (H : E → E → ℝ)
    (h : ∀ x y z, H y z - H (x*y) z + H x (y*z) - H x y = 0) :
    H meridian longitude = H longitude meridian := by
  let r (x y : F) := H (u x) (u y) - H 1 1
  have r₀ (x : F) : r x 1 = 0 := by
    have e := h (u x) 1 1
    simp only [mul_one] at e
    unfold r
    rw [map_one];linarith
  have rc (x y z : F) : r y z - r (x*y) z + r x (y*z) - r x y = 0 := by
    simp only [r,map_mul]
    linarith [h (u x) (u y) (u z)]
  let d (x : F) := H meridian (u x) - H (u (φ x)) meridian - path r (φ x) + path r x
  have hd (x y : F) : d (x*y) = d x + d y := by
    simp only [d,map_mul,path_add r₀ rc]
    have h₁ := h meridian (u x) (u y)
    have h₂ := h (u (φ x)) meridian (u y)
    have h₃ := h (u (φ x)) (u (φ y)) meridian
    rw [commute_twist] at h₁
    rw [commute_twist] at h₂
    unfold r
    linarith
  have z := commutator_zero d hd
  unfold d at z
  rw [φc] at z
  change H meridian (u c) = H (u c) meridian
  linarith

end ZeroSeminorm.Vol
