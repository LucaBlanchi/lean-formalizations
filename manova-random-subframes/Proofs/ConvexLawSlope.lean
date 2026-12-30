module

public import Proofs.ConvexLawCompare
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

theorem tilt (hf : ConvexOn ℝ (Set.Ici 0) f) (hm : 0 ≤ M) :
    ∃ c : ℝ, let g := fun x => f x-c*x
    ConvexOn ℝ (Set.Ici 0) g ∧ AntitoneOn g (Set.Icc (0:ℝ) (M+1)) ∧
      ∀ y, M+2 ≤ y → g (M+2) ≤ g y := by
  let c := f (M+2) - f (M+1)
  let g := fun x => f x-c*x
  have hg : ConvexOn ℝ (Set.Ici 0) g := by
    refine ⟨hf.1,fun x hx y hy a b ha hb he => ?_⟩
    have hh := hf.2 hx hy ha hb he
    simp only [g,smul_eq_mul] at hh ⊢
    linarith
  have hc : g (M+2) = g (M+1) := by unfold g c; ring
  have h1 : M+1 ∈ Set.Ici (0:ℝ) := by simp;linarith
  have h2 : M+2 ∈ Set.Ici (0:ℝ) := by simp;linarith
  have h3 : M+1 < M+2 := by linarith
  have h (x : ℝ) (hx : 0 ≤ x) (h : x < M+1) : g (M+1) ≤ g x := by
    have he := hg.slope_mono_adjacent hx h2 h h3
    rw [hc,sub_self,zero_div] at he
    exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ (sub_pos.mpr h)).mp he)
  refine ⟨c,hg,?_,?_⟩
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hlt
    · exact le_rfl
    rcases hy.2.eq_or_lt with he|hl
    · rw [he] at hlt ⊢;exact h x hx.1 hlt
    have he := hg.slope_mono_adjacent hx.1 h1 hlt hl
    have hd := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h y hy.1 hl)) (sub_nonneg.mpr hl.le)
    exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ (sub_pos.mpr hlt)).mp (he.trans hd))
  intro y hy
  rcases hy.eq_or_lt with rfl|hlt
  · exact le_rfl
  have he := hg.slope_mono_adjacent h1 (show y ∈ Set.Ici (0:ℝ) from (show 0 ≤ M+2 by linarith).trans hy)
    h3 hlt
  rw [←hc,sub_self,zero_div] at he
  exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr hlt)).mp he)

def secant (f : ℝ → ℝ) (t x : ℝ) := (f x-f (x+t))/t

theorem secant_le (hf : ConvexOn ℝ (Set.Ici 0) f) (hd : AntitoneOn f (Set.Icc (0:ℝ) (M+1)))
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) M) (hy : 0 ≤ y) (ht : 0 < t) (ht' : t ≤ 1)
    (he : 0 ≤ ε) (hc : f x - f (x+t) ≤ ε) :
    f x + x*secant f t x - y*secant f t x ≤ f y + ε := by
  have hx' : x+t ∈ Set.Icc (0:ℝ) (M+1) := ⟨add_nonneg hx.1 ht.le,add_le_add hx.2 ht'⟩
  have hxt : x < x+t := by linarith
  have hh : (f (x+t)-f x) / ((x+t)-x) = -secant f t x := by
    rw [secant,←neg_div,neg_sub,add_sub_cancel_left]
  by_cases h : y < x
  · have hs := hf.slope_mono_adjacent hy hx'.1 h hxt
    rw [hh,div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith
  by_cases h' : x+t < y
  · have hs := hf.slope_mono_adjacent hx.1 hy hxt h'
    rw [hh,le_div_iff₀ (sub_pos.mpr h')] at hs
    have hw : secant f t x*t = f x-f (x+t) := div_mul_cancel₀ _ ht.ne'
    linarith
  have hs : 0 ≤ secant f t x := div_nonneg
    (sub_nonneg.mpr (hd ⟨hx.1,hx.2.trans (by linarith)⟩ hx' hxt.le)) ht.le
  have hg := hd ⟨hy,(not_lt.mp h').trans hx'.2⟩ hx' (not_lt.mp h')
  linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp h)) hs]

end ConvexLaw

end ManovaMoments
