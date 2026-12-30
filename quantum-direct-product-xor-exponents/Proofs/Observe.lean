module

public import Proofs.Orbit
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Spectral readout of a real symmetric observable in the query model. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers
open scoped Classical
variable {I : Type} [Fintype I] {B : End I}

theorem diagonalize (hb : self B) :
    ∃ (G : Gate I) (eigen : Vec I),∀ v i,G.act (B v) i = eigen i * G.act v i := by
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] Vec I := WithLp.linearEquiv 2 ℝ _
  let D := e.symm.toLinearMap.comp (B.comp e.toLinearMap)
  have he (u : EuclideanSpace ℝ I) : e (D u) = B (e u) := e.apply_symm_apply _
  have hx (u w : EuclideanSpace ℝ I) : inner ℝ u w = dot (e u) (e w) := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun _ _ => Real.inner_apply _ _
  have hd : D.IsSymmetric := by
    intro x y
    rw [hx,hx,he,he,hb]
  let A := hd.eigenvectorBasis rfl
  let J := Fin (Module.finrank ℝ (EuclideanSpace ℝ I))
  let r : I ≃ J := Fintype.equivOfCardEq (by simp [J])
  let g : End I :=
    { toFun := fun v i => A.repr (e.symm v) (r i)
      map_add' := by intro u v;ext i;simp
      map_smul' := by intro c v;ext i;simp }
  have hg (u v) : dot (g u) (g v) = dot u v := by
    have hu := A.repr.inner_map_map (e.symm u) (e.symm v)
    rw [PiLp.inner_apply,hx,e.apply_symm_apply,e.apply_symm_apply] at hu
    refine Eq.trans ?_ hu
    simp only [Real.inner_apply]
    exact r.sum_comp (fun j => A.repr (e.symm u) j * A.repr (e.symm v) j)
  refine ⟨⟨g,hg⟩,fun i => hd.eigenvalues rfl (r i),fun v i => ?_⟩
  have hh : e.symm (B v) = D (e.symm v) := by
    apply e.injective;rw [he,e.apply_symm_apply,e.apply_symm_apply]
  have hw : D (A (r i)) = hd.eigenvalues rfl (r i) • A (r i) :=
    hd.apply_eigenvectorBasis rfl _
  change A.repr (e.symm (B v)) (r i) = _*A.repr (e.symm v) (r i)
  rw [hh,A.repr_apply_apply,A.repr_apply_apply,←hd,hw,real_inner_smul_left]

theorem observe (hb : self B) :
    ∃ (G : Gate I) (g : Vec I),∀ v c,
      (∑ i,(G.act v i)^2*(g i-c)^2) = dot (B v-c • v) (B v-c • v) ∧
      (∑ i,(G.act v i)^2*(g i-c)) = dot v (B v-c • v) := by
  obtain ⟨G,g,h⟩ := diagonalize hb
  refine ⟨G,g,fun v c => ?_⟩
  rw [←G.preserve (B v-c • v),←G.preserve v,map_sub,map_smul]
  constructor <;>refine sum_congr rfl fun i _ => ?_ <;>simp [h] <;>ring

end DirectProduct.Counting
