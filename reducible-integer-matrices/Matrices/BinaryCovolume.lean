module

public import Matrices.BinaryArea
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices
open Submodule Module MeasureTheory Matrix Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem binaryArea_change (u v : E) (a b c d : ℝ) :
    binaryArea (a • u + b • v) (c • u + d • v) = |a*d-b*c| * binaryArea u v := by
  apply (sq_eq_sq₀ (show 0 ≤ binaryArea _ _ from sqrt_nonneg _)
    (mul_nonneg (abs_nonneg _) (show 0 ≤ binaryArea _ _ from sqrt_nonneg _))).mp
  rw [binaryArea_sq,mul_pow,sq_abs,binaryArea_sq]
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm v u]
  ring

theorem binaryArea_int_change (u v : E) (a b c d : ℤ) :
    binaryArea (a • u + b • v) (c • u + d • v) = |((a*d-b*c : ℤ) : ℝ)| * binaryArea u v := by
  simp only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_sub,Int.cast_mul]
  exact binaryArea_change _ _ _ _ _ _

theorem binaryArea_eq_of_span {u v x y : E} (hp : 0 < binaryArea u v)
    (he : span ℤ ({u,v} : Set E) = span ℤ ({x,y} : Set E)) :
    binaryArea u v = binaryArea x y := by
  have hm (a b c d : E) (ha : 0 < binaryArea a b)
      (hs : span ℤ ({a,b} : Set E) = span ℤ ({c,d} : Set E)) :
      0 < binaryArea c d ∧ binaryArea c d ≤ binaryArea a b := by
    obtain ⟨i,j,hi⟩ := mem_span_pair.mp (show a ∈ span ℤ ({c,d} : Set E) by rw [← hs]; exact subset_span (by simp))
    obtain ⟨k,l,hk⟩ := mem_span_pair.mp (show b ∈ span ℤ ({c,d} : Set E) by rw [← hs]; exact subset_span (by simp))
    have hh := binaryArea_int_change c d i j k l
    rw [hi,hk] at hh
    have hz : 0 < |((i*l-j*k : ℤ) : ℝ)| * binaryArea c d := ha.trans_eq hh
    have hcd := pos_of_mul_pos_right hz (abs_nonneg _)
    have hdet := pos_of_mul_pos_left hz hcd.le
    have h₁ : 1 ≤ |((i*l-j*k : ℤ) : ℝ)| := by
      have h₂ : (0 : ℤ) < |i*l-j*k| := by exact_mod_cast hdet
      exact_mod_cast (show (1:ℤ) ≤ |i*l-j*k| from h₂)
    exact ⟨hcd,hh.symm ▸ le_mul_of_one_le_left hcd.le h₁⟩
  have hh := hm u v x y hp he
  exact le_antisymm (hm x y u v hh.1 he.symm).2 hh.2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem binaryArea_covolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : finrank ℝ E = 2) {u v : E} (he : span ℤ ({u,v} : Set E) = L) :
    binaryArea u v = ZLattice.covolume L := by
  have hr : Set.range (![u,v] : Fin 2 → E) = ({u,v} : Set E) := by
    ext x
    simp [eq_comm,or_comm]
  have hs : span ℝ (Set.range (![u,v] : Fin 2 → E)) = ⊤ := by
    apply top_unique
    rw [← (IsZLattice.span_top (K := ℝ) (L := L)),hr,← he]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ _)
  have hc : Fintype.card (Fin 2) = finrank ℝ E := (Fintype.card_fin 2).trans hd.symm
  have hl := linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge hc
  let a := basisOfLinearIndependentOfCardEqFinrank' ![u,v] hl hc
  have ha : ⇑a = ![u,v] := by simp [a]
  let e := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  have hev : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def,OrthonormalBasis.coe_toBasis,e.volume_parallelepiped,ENNReal.toReal_one]
  have heq : span ℤ (Set.range a) = L := by rw [ha,hr,he]
  have hh : ZLattice.covolume L = |(e.toBasis.toMatrix ![u,v]).det| := by
    rw [← heq,ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain a volume),
      ZSpan.measureReal_fundamentalDomain a volume e.toBasis,hev,mul_one,ha,Basis.det_apply]
  rw [hh]
  apply (sq_eq_sq₀ (show 0 ≤ binaryArea u v from sqrt_nonneg _) (abs_nonneg _)).mp
  have hm : (Matrix.of fun i j => e.repr (![u,v] j) i) = e.toBasis.toMatrix ![u,v] := by
    ext i j
    rw [Matrix.of_apply,Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
  rw [← binaryArea_gram,Matrix.gram_eq_conjTranspose_mul e ![u,v],hm,Matrix.det_mul,
    Matrix.det_conjTranspose,star_trivial,sq_abs,sq]

end Matrices
