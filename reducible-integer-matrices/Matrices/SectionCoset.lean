module

public import Matrices.IntegralSectionVolume

@[expose] public section


namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section

variable {n : ℕ}

def sectionCosetSet (l : Fin n → Fin 2) (γ : GL (Fin n) ℤ) (b : Body) (T : ℝ)
    (v : FlagEntry l → ℤ) (q : ℕ) :=
  {z : FlagEntry l → ℤ | InRegion b T ((flagIntMatrix l γ (v + q • z)).map (Int.castRingHom ℚ))}

theorem section_coset_sandwich (l : Fin n → Fin 2) (hl : Monotone l)
    (γ : GL (Fin n) ℤ) (W : RatSpace n)
    (hw : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | l j = 0}) = W)
    (e : SectionSpace l ≃L[ℝ] SectionSpace l)
    (he : e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin)
    (b : Body) (v : FlagEntry l → ℤ) {q : ℕ} {T : ℝ} (hq : 0 < q) (ht : 0 < T)
    (hr : (q:ℝ) * latticeCellRadius (entryLattice e) ≤ T) :
    let d := Fintype.card (FlagEntry l)
    let s := sectionCosetSet l γ b T v q
    let V := sectionVolume l b (euclideanSpan W)
    let r := (q:ℝ)*latticeCellRadius (entryLattice e)
    s.Finite ∧ (T-r)^d * V ≤ s.ncard * ((q:ℝ)^d * |e.toLinearMap.det|) ∧
      s.ncard * ((q:ℝ)^d * |e.toLinearMap.det|) ≤ (T+r)^d * V := by
  intro d s V r
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  let f (z : FlagEntry l → ℤ) := e (intPoint v) + (q:ℝ) • e (intPoint z)
  have hf : Function.Injective f := by
    intro a c h'
    exact intPoint_injective (e.injective (smul_right_injective _ hq'.ne' (add_left_cancel h')))
  have he' (z) : f z = e (intPoint (v + q • z)) := by
    unfold f
    rw [← map_smul, ← map_add]
    congr 1
    ext i
    simp [intPoint]
  have hm (z) : z ∈ s ↔ f z ∈ orthogonalSection l Q b T := by
    change InRegion b T _ ↔ sectionMatrix l Q (f z) ∈ matrixBody b T
    rw [inRegion_iff_matrixBody _ ht.le,he',sectionMatrix_integral l hl γ hQ h e he]
  have hs : f '' s = cosetRegion (entryLattice e) (e (intPoint v)) q (orthogonalSection l Q b T) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(hm z).mp hz, _, (mem_entryLattice e).mpr ⟨z,rfl⟩,rfl⟩
    · rintro ⟨hx,y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := (mem_entryLattice e).mp hy
      exact ⟨z,(hm z).mpr hx,rfl⟩
  have hfin := cosetRegion_finite (entryLattice e) (e (intPoint v)) hq'
    (isBounded_closedBall.subset (orthogonalSection_subset_ball l hQ b ht.le))
  rw [← hs] at hfin
  refine ⟨hfin.of_finite_image hf.injOn,?_⟩
  have hh := cosetRegion_section l hQ b (entryLattice e) (e (intPoint v)) hq' ht hr
  rw [← hs,Set.ncard_image_of_injective s hf, entryLattice_covolume,
    sectionSpan_integral l hl γ W hw h] at hh
  exact hh

end
end Matrices
