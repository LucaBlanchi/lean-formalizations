module

public import Proofs.Cross.Separation

/-! Central projection from a spherical hemisphere onto an affine hyperplane. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}
abbrev LocalSpace (k : ℕ) := ℝ × (Fin k → ℂ)

variable (d : Fin (k+1)) (v : ℂ)

def affine (y : LocalSpace k) (t : ℕ) : ℂ :=
  if h : t < k+1 then
    d.insertNth (α := fun _ => ℂ) (v*(1+y.1*Complex.I)) y.2 ⟨t,h⟩
  else 0

lemma affine_main (y : LocalSpace k) : affine d v y d = v*(1+y.1*Complex.I) := by
  simp only [affine,dite_eq_left d.isLt,Fin.insertNth_apply_same]

lemma affine_other (y : LocalSpace k) (j : Fin k) : affine d v y (d.succAbove j) = y.2 j := by
  simp only [affine,dite_eq_left (d.succAbove j).isLt]
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) d _ y.2 j

lemma affine_fits (y : LocalSpace k) : Fits (2*k+2) (affine d v y) := by
  constructor <;> intro t h <;> simp [affine,show ¬t < k+1 by omega]

lemma affine_ne (hv : v ≠ 0) (y : LocalSpace k) : affine d v y ≠ 0 := by
  intro e
  have p := congrArg (fun x : Pt => x d / v) e
  simp [affine_main,hv] at p
  simpa using congrArg Complex.re p

lemma affine_cont : Continuous (affine d v) := by
  apply continuous_pi
  intro i
  by_cases h : i < k+1
  · have g (t : Fin (k+1)) : Continuous (fun y : LocalSpace k => affine d v y t) := by
      refine d.succAboveCases ?_ ?_ t
      · simp only [affine_main];fun_prop
      intro j
      simp only [affine_other];fun_prop
    exact g ⟨i,h⟩
  simp [affine,h]; exact continuous_const

def slope (x : Pt) : LocalSpace k :=
  ((x d / v).im / (x d / v).re,fun j => x (d.succAbove j) / ((x d / v).re : ℂ))

lemma slope_smul (x : Pt) {t : ℝ} (ht : t ≠ 0) : slope d v (t • x) = slope d v x := by
  simp [slope,Complex.real_smul, mul_div_assoc, mul_div_mul_left _ _ ht,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht)]

lemma slope_affine (hv : v ≠ 0) (y : LocalSpace k) : slope d v (affine d v y) = y := by
  simp [slope,affine_main,affine_other,hv]

lemma affine_slope (hv : v ≠ 0) {x : Pt} (hx : Fits (2*k+2) x) (h : 0 < (x d / v).re) :
    affine d v (slope d v x) = (x d / v).re⁻¹ • x := by
  have g (t : Fin (k+1)) : affine d v (slope d v x) t = (x d / v).re⁻¹ • x t := by
    refine d.succAboveCases ?_ ?_ t
    · rw [affine_main,Complex.real_smul]
      let z := x d / v
      change v * (1 + ↑(z.im / z.re) * Complex.I) = ↑z.re⁻¹ * x d
      have e : x d = v*z := (mul_div_cancel₀ _ hv).symm
      have f : (z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
      rw [Complex.ofReal_inv,Complex.ofReal_div,e]
      field_simp
      rw [Complex.re_add_im]
    intro j
    rw [affine_other,Complex.real_smul]
    simp [slope,div_eq_mul_inv,mul_comm]
  funext t
  by_cases h : t < k+1
  · exact g ⟨t,h⟩
  simp [affine,h,hx.1 _ (by omega : 2*k+2 ≤ 2*t)]

end CyclicBar.Geo
