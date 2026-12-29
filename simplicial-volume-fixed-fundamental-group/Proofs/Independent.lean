module

public import Proofs.Induce

@[expose] public section

namespace DenseSpectrum

open Finset Set
open scoped Classical

theorem obstruction (s : Finset Path) (a : Path → ℝ) (u : compressed → ℝ)
    (hu : FiniteColumns ((∑ i ∈ s, a i • induce (paths i)) - δ u)) :
    ∀ x ∈ s, a x = 0 := by
  let v := fun g => (∑ i ∈ s, a i * (sheetPrimitive (paths i) true g - sheetPrimitive (paths i) false g))
                    - u (j true g) + u (j false g)
  have he (n : ℕ) : v (marker n) = ∑ i ∈ s, a i * (paths i).seq n := by
    simp [v,agree_marker n,sheet_marker]
  have h₀ : v 1 = 0 := by
    simp [v,sheetPrimitive,primitiveAt_one]
  let c := (∑ i ∈ s, a i • induce (paths i)) - δ u
  have hv : FiniteColumns (δ v) := by
    intro y
    refine (((hu (j true y)).prod (hu (j false y))).image (fun p => p.1 - p.2)).subset ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨(c (j true x) (j true y),c (j false x) (j false y)),⟨mem_range_self (j true x),mem_range_self (j false x)⟩,?_⟩
    simp only [c,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,induced_primitives,
      δ,v,map_mul,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
    ring
  intro x hx
  by_contra hne
  let w := fun g => (a x)⁻¹ * v g
  have hw : FiniteColumns (δ w) := by
    have hh : δ w = (a x)⁻¹ • δ v := by
      funext j k
      simp only [δ,w,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add]
    rw [hh]
    exact hv.smul _
  let : Group.FG Base := fg_base
  apply finite_columns_obstruction w hw (by simp [w,h₀])
  intro n
  obtain ⟨m,hm,hm'⟩ := isolate_position s x n
  refine ⟨marker m,?_⟩
  unfold w
  rw [he m,sum_eq_single_of_mem x hx,hm,inv_mul_cancel_left₀ hne]
  · rfl
  · intro j hj hjx
    rw [hm' j hj hjx,mul_zero]

theorem answer :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ ∃ c : G → G → ℝ, Cocycle c ∧
      (∀ g h, |c g h| ≤ 234) ∧
      (∀ u : G → ℝ, ¬ FiniteColumns (c - δ u)) ∧
      ∀ u : G → ℝ, c - δ u ∉ Submodule.span ℝ (weakIntegral G) := by
  classical
  let x : Path := fun _ => false
  have h (u : compressed → ℝ) : ¬FiniteColumns (induce (paths x) - δ u) := by
    intro hu
    exact one_ne_zero (obstruction {x} (fun _ => 1) u (by simpa using hu) x (mem_singleton_self _))
  exact ⟨compressed,inferInstance,fg_compressed,induce (paths x),induce_cocycle _,induce_bound _,
    h,fun u hh => h u (span_finite hh)⟩

end DenseSpectrum
