module

public import Matrices.AdelicAdditiveResidue
public import Matrices.AdelicAdditiveNormSum

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def additiveTile (z : AdeleRing (𝓞 K) K) :=
  (fun x => x+z) ⁻¹' additiveAdeleCell (𝓞 K) K

theorem additiveTile_volume (z : AdeleRing (𝓞 K) K) :
    additiveAdeleHaar (𝓞 K) K (additiveTile z) = 1 := by
  rw [additiveTile,measure_preimage_add_right,additiveAdeleHaar_cell]

theorem additiveTile_small (v : HeightOneSpectrum (𝓞 K)) (z : AdeleRing (𝓞 K) K) :
    additiveAdeleHaar (𝓞 K) K (additiveTile z ∩ additiveSmall v) ≤
      (v.asIdeal.absNorm : ℝ≥0∞)⁻¹ := by
  let Q := 𝓞 K ⧸ v.asIdeal
  let : Fintype Q := Fintype.ofFinite _
  choose a ha using (Ideal.Quotient.mk_surjective (I:=v.asIdeal))
  let μ := additiveAdeleHaar (𝓞 K) K
  let S := additiveTile z ∩ additiveSmall v
  let t (i : Q) := (fun x => x + additiveTranslate (a i)) ⁻¹' S
  have hd : Pairwise (Function.onFun Disjoint t) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h ((ha i).symm.trans ((additiveTranslate_separate v _ _ x hx.2 hy.2).trans (ha j)))
  have hs : MeasurableSet S := ((measurable_id.add_const z)
    (additiveAdeleCell_measurable (𝓞 K) K)).inter (additiveSmall_open v).measurableSet
  have hh : μ (⋃ i : Q, t i) ≤ 1 := by
    rw [← additiveTile_volume z]
    apply measure_mono
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact additiveTranslate_cell z x (a i) hi.1
  have hv (i : Q) : μ (t i) = μ S := measure_preimage_add_right μ _ _
  rw [measure_iUnion hd (fun i => (measurable_id.add_const _) hs)] at hh
  simp_rw [hv,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hc : Fintype.card Q = v.asIdeal.absNorm := (Nat.card_eq_fintype_card (α:=Q)).symm
  rw [hc] at hh
  have hn : (v.asIdeal.absNorm : ℝ≥0∞) ≠ 0 := by exact_mod_cast (lt_trans Nat.zero_lt_one (additiveNorm_gt v)).ne'
  rw [← one_div,ENNReal.le_div_iff_mul_le (.inl hn) (.inl (by finiteness)),mul_comm]
  exact hh

end
end Matrices
