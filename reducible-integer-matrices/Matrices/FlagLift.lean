module

public import Matrices.FlagLayer
public import Matrices.ReducedExistence
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Γ : Submodule ℤ E} {W : ℕ → Submodule ℝ E} {m : Fin r → ℕ}

abbrev layerAt (W : ℕ → Submodule ℝ E) (i : Fin r) := flagLayer (W i.val) (W (i.val+1))

structure FlagFrames (Γ : Submodule ℤ E) (W : ℕ → Submodule ℝ E) (m : Fin r → ℕ) where
  mono : Monotone W
  start : W 0 = ⊥
  last : W r = ⊤
  v : ∀ i, Fin (m i) → layerAt W i
  w : ∀ i, Fin (m i) → layerAt W i
  u : ∀ i, Fin (m i) → Fin (m i) → ℝ
  frame : ∀ i, ReducedFrame (v i) (w i) (u i)
  li : ∀ i, LinearIndependent ℝ (v i)
  intspan : ∀ i, span ℤ (Set.range (v i)) = flagLayerLattice Γ (W i.val) (W (i.val+1))
  full : ∀ i, span ℝ (Set.range (v i)) = ⊤

theorem flagFrames_nonempty (hm : Monotone W) (h0 : W 0 = ⊥) (hr : W r = ⊤)
    (hd : ∀ i, finrank ℝ (layerAt W i) = m i)
    (hdisc : ∀ i : Fin r, DiscreteTopology (Γ.map ((W i.val)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)))
    (hs : ∀ i : Fin r, span ℝ ((Γ.comap ((W (i.val+1)).subtype.restrictScalars ℤ)) :
      Set (W (i.val+1))) = ⊤) : Nonempty (FlagFrames Γ W m) := by
  have hh (i : Fin r) :
      ∃ (v w : Fin (m i) → layerAt W i) (u : Fin (m i) → Fin (m i) → ℝ),
        ReducedFrame v w u ∧ LinearIndependent ℝ v ∧
        span ℤ (Set.range v) = flagLayerLattice Γ (W i.val) (W (i.val+1)) := by
    have := hdisc i
    have := flagLayerLattice_discrete Γ _ _ (hm (Nat.le_succ i.val))
    exact exists_reduced_frame _ (flagLayerLattice_full Γ _ _ (hs i)) (hd i)
  choose v w u h hv hv' using hh
  exact ⟨⟨hm,h0,hr,v,w,u,h,hv,hv',fun i =>
    (hv i).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hd])⟩⟩

namespace FlagFrames
variable (F : FlagFrames Γ W m)

theorem reduce_prefix (y : E) (a : ℕ) (ha : a ≤ r) :
    ∃ z ∈ Γ, z ∈ W a ∧ ∀ i : Fin r, i.val < a →
      ∃ t : Fin (m i) → ℝ, (∀ j, t j ∈ Set.Ico (0 : ℝ) 1) ∧
        (layerAt W i).orthogonalProjectionOnto (y-z) = ∑ j, t j • F.v i j := by
  induction a generalizing y with
  | zero => exact ⟨0,Γ.zero_mem,(W 0).zero_mem,fun i hi => by omega⟩
  | succ a ih =>
    let i : Fin r := ⟨a,ha⟩
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp
      (show (layerAt W i).orthogonalProjectionOnto y ∈ span ℝ (Set.range (F.v i)) by
        rw [F.full]; trivial)
    have hm : (∑ j, ⌊c j⌋ • F.v i j) ∈ flagLayerLattice Γ (W a) (W (a+1)) := by
      rw [← F.intspan i]
      exact sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self j))
    obtain ⟨x,hx,hp⟩ := hm
    change (layerAt W i).orthogonalProjectionOnto x = _ at hp
    obtain ⟨z,hz,hza,ht⟩ := ih (y-x) (by omega)
    refine ⟨x+z,Γ.add_mem hx.1 hz,(W (a+1)).add_mem hx.2 (F.mono (Nat.le_succ a) hza),?_⟩
    intro k hk
    rw [← sub_sub]
    by_cases h : k.val < a
    · exact ht k h
    have he : k = i := Fin.ext (by change k.val = a; omega)
    subst k
    refine ⟨fun j => Int.fract (c j),fun j => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    rw [map_sub,flagLayer_zero (W i.val) (W (i.val+1)) hza,sub_zero,map_sub,hp]
    simp only [Int.fract,sub_smul,Finset.sum_sub_distrib,Int.cast_smul_eq_zsmul,hc]

theorem lift (i : Fin r) (j : Fin (m i)) :
    ∃ y ∈ Γ, y ∈ W (i.val+1) ∧ (layerAt W i).orthogonalProjectionOnto y = F.v i j ∧
      ∀ p : Fin r, p < i → ∃ t : Fin (m p) → ℝ, (∀ a, t a ∈ Set.Ico (0 : ℝ) 1) ∧
        (layerAt W p).orthogonalProjectionOnto y = ∑ a, t a • F.v p a := by
  have hm : F.v i j ∈ flagLayerLattice Γ (W i.val) (W (i.val+1)) := by
    rw [← F.intspan]; exact subset_span (Set.mem_range_self _)
  obtain ⟨x,hx,hp⟩ := hm
  obtain ⟨z,hz,hza,ht⟩ := F.reduce_prefix x i.val i.isLt.le
  refine ⟨x-z,Γ.sub_mem hx.1 hz,(W _).sub_mem hx.2 (F.mono (Nat.le_succ _) hza),?_,ht⟩
  rw [map_sub,flagLayer_zero _ _ hza,sub_zero]
  exact hp

end FlagFrames
end
end Matrices
