module

public import Proofs.FiniteRestriction
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical
variable {G H : Type} [Group G] [Group H]
def boundary (G : Type) [Group G] : (G × G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun p : G × G =>
    Finsupp.single (p.1*p.2) 1 - Finsupp.single p.1 1 - Finsupp.single p.2 1)

def toReal (G : Type) : (G × G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℝ) :=
  Finsupp.linearCombination ℤ (fun p : G × G => Finsupp.single p 1)

def faces (G : Type) [Group G] : (G × G × G →₀ ℝ) →ₗ[ℝ] (G × G →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun p : G × G × G =>
    Finsupp.single (p.1,p.2.1) 1 + Finsupp.single (p.1*p.2.1,p.2.2) 1 -
      Finsupp.single (p.2.1,p.2.2) 1 - Finsupp.single (p.1,p.2.1*p.2.2) 1)

def Positive (G : Type) [Group G] :=
  ∃ (z : G × G →₀ ℤ) (ε : ℝ), boundary G z = 0 ∧ 0 < ε ∧
    ∀ t : G × G × G →₀ ℝ,
      let w := toReal G z + faces G t
      ε ≤ ∑ p ∈ w.support, |w p|

theorem factor {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (p : X →ₗ[ℤ] Y)
    (q : X →ₗ[ℤ] ℝ) (h : ∀ x, p x = 0 → q x = 0) :
    ∃ r : Y →ₗ[ℤ] ℝ, ∀ x, r (p x) = q x := by
  let f := p.rangeRestrict
  have hf : Function.Surjective f := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  let g := q ∘ Function.surjInv hf
  have e (x : X) : g (f x) = q x := by
    have hh := h (Function.surjInv hf (f x) - x) (by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (Function.surjInv_eq hf (f x))))
    rw [map_sub,sub_eq_zero] at hh
    exact hh
  let a : p.range →ₗ[ℤ] ℝ := {
    toFun := g
    map_add' := by
      intro x y
      obtain ⟨x,rfl⟩ := hf x
      obtain ⟨y,rfl⟩ := hf y
      rw [← map_add,e,e,e,map_add]
    map_smul' := by
      intro n x
      obtain ⟨x,rfl⟩ := hf x
      rw [← map_smul,e,e,map_smul]; rfl }
  have : Module.Injective ℤ ℝ := (Module.Baer.of_divisible ℝ).injective
  obtain ⟨r,hr⟩ := Module.Injective.out p.range.subtype (Submodule.subtype_injective _) a
  exact ⟨r,fun x => (hr (f x)).trans (e x)⟩

lemma detects_cycle {c : G → G → ℝ} (h : ¬ ∃ f : G → ℝ, ∀ x y, c x y = f (x*y) - f x - f y) :
    ∃ z, boundary G z = 0 ∧ Finsupp.linearCombination ℝ (Function.uncurry c) (toReal G z) ≠ 0 := by
  let e := Finsupp.linearCombination ℝ (Function.uncurry c)
  let q := (e.restrictScalars ℤ).comp (toReal G)
  by_contra! hn
  obtain ⟨r,hr⟩ := factor (boundary G) q hn
  apply h
  refine ⟨fun x => r (Finsupp.single x 1),?_⟩
  intro x y
  have hh := hr (Finsupp.single (x,y) 1)
  simpa [q,boundary,toReal,e,Function.uncurry] using hh.symm

lemma Detects.positive (h : Detects G) : Positive G := by
  obtain ⟨c,hc,he,hn⟩ := h
  obtain ⟨z,hz,hz'⟩ := detects_cycle hn
  let e := Finsupp.linearCombination ℝ (Function.uncurry c)
  have he' : e.comp (faces G) = 0 := by
    apply Finsupp.lhom_ext'
    rintro ⟨x,y,z⟩
    ext
    simp [faces,e,Function.uncurry,he,sub_sub]
  refine ⟨z,|e (toReal G z)|,hz,abs_pos.mpr hz',?_⟩
  intro t
  let w := toReal G z + faces G t
  have hw : e w = e (toReal G z) := by
    unfold w
    rw [map_add,← LinearMap.comp_apply,he']; simp
  rw [← hw]
  change |e w| ≤ ∑ p ∈ w.support, |w p|
  unfold e
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p _
  rw [smul_eq_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hc _ _)

end ProfiniteFibres.Euler
