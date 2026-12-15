module

public import Matrices.EntryCell
public import Matrices.ResidueCells
public import Matrices.EntryDiagonalResidue

@[expose] public section


namespace Matrices
open Matrix Module MeasureTheory Metric
open scoped Pointwise

variable {ι : Type} [Fintype ι] (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)

theorem entry_residue_upper {q : ℕ} (hq : 0 < q)
    (B : Finset (Matrix ι Unit (ZMod q))) {T : ℝ} (ht : q*latticeCellRadius (entryLattice e) ≤ T)
    (s : Set (ι → ℤ)) (hs : ∀ v ∈ s, ‖e (intPoint v)‖ ≤ T)
    (hb : ∀ v ∈ s, (entryColumn v).map (Int.castRingHom (ZMod q)) ∈ B) :
    s.Finite ∧ (s.ncard : ℝ) ≤
      ((B.card : ℝ) / (q:ℝ) ^ Fintype.card ι) * (2*T)^Fintype.card ι *
      volume.real (closedBall (0 : EuclideanSpace ℝ ι) 1) / |LinearMap.det e.toLinearMap| := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let L := entryLattice e
  let K := closedBall (0 : EuclideanSpace ℝ ι) 1
  let y (a : ↥B) : ι → ℤ := fun i => (a.val i ()).val
  let x (a : ↥B) := e (intPoint (y a))
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht' : 0 ≤ T := (mul_nonneg hq'.le (latticeCellRadius_nonneg _)).trans ht
  have hx : distinctResidues L x q := by
    intro a b z hz h
    obtain ⟨w,rfl⟩ := (mem_entryLattice e).mp hz
    unfold x at h
    rw [← map_sub,← map_smul] at h
    have hu := e.injective h
    apply Subtype.ext
    ext i j
    cases j
    have hj : (y a i : ℝ) - y b i = q * (w i : ℝ) :=
      congrArg (fun z : EuclideanSpace ℝ ι => z i) hu
    have hk : y a i - y b i = (q:ℤ) * w i := by exact_mod_cast hj
    have hm := (ZMod.intCast_eq_intCast_iff_dvd_sub (y b i) (y a i) q).mpr ⟨w i,hk⟩
    simpa [y] using hm.symm
  let f (z : ι → ℤ) := e (intPoint z)
  have hsub : f '' s ⊆ residueRegion L x q (T • K) := by
    rintro _ ⟨v,hv,rfl⟩
    let a : ↥B := ⟨_,hb v hv⟩
    have hu (i : ι) : (q:ℤ) ∣ v i - y a i := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [y,a,entryColumn]
    choose z hz using hu
    apply Set.mem_iUnion.mpr
    refine ⟨a,?_,e (intPoint z),(mem_entryLattice e).mpr ⟨z,rfl⟩,?_⟩
    · rw [show K = closedBall (0 : EuclideanSpace ℝ ι) 1 from rfl,
        _root_.smul_closedBall _ _ zero_le_one,smul_zero,Real.norm_eq_abs,abs_of_nonneg ht',
        mul_one,mem_closedBall,dist_zero_right]
      exact hs _ hv
    · unfold f x
      rw [← map_smul,← map_add]
      apply congrArg e
      ext i
      have hh : (v i : ℝ) - y a i = q * (z i : ℝ) := by exact_mod_cast hz i
      change (y a i : ℝ) + q * (z i : ℝ) = v i
      linarith
  have hfin := residueRegion_finite L x hq' ((isBounded_closedBall (x := 0) (r := 1)).smul₀ T)
  have hf : Function.Injective f := e.injective.comp intPoint_injective
  refine ⟨(hfin.subset hsub).of_finite_image hf.injOn,?_⟩
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective s hf] at hcard
  have hh := (residueRegion_convex L x volume (K := K) isBounded_closedBall
    (convex_closedBall _ _) (Set.Subset.refl _) hq' ht hx).2
  rw [Fintype.card_coe,finrank_euclideanSpace,entryLattice_covolume] at hh
  refine (Nat.cast_le.mpr hcard).trans (hh.trans ?_)
  have hle : T + q*latticeCellRadius L ≤ 2*T := by unfold L; linarith
  have hpos := latticeCellRadius_nonneg L
  gcongr

end Matrices
