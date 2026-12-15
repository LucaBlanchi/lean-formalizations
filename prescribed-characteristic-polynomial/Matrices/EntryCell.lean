module

public import Matrices.CellHeight
public import Matrices.LatticeCovolumeMap

@[expose] public section


namespace Matrices
open Matrix Module Submodule MeasureTheory Metric
noncomputable section
variable {ι : Type} [Fintype ι]

def intPoint (z : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i : ℝ)

omit [Fintype ι] in
theorem intPoint_injective : Function.Injective (intPoint (ι := ι)) := by
  intro x y h
  funext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun z : EuclideanSpace ℝ ι => z i) h)

def entryLattice (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :=
  ZLattice.comap ℝ (span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) e.symm.toLinearMap

variable (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)

instance : DiscreteTopology (entryLattice e) := by unfold entryLattice; infer_instance

instance : IsZLattice ℝ (entryLattice e) := by unfold entryLattice; infer_instance

theorem mem_entryLattice {x : EuclideanSpace ℝ ι} :
    x ∈ entryLattice e ↔ ∃ z, e (intPoint z) = x := by
  change e.symm x ∈ span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) ↔ _
  rw [Basis.mem_span_iff_repr_mem]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, e.symm.injective ?_⟩
    rw [e.symm_apply_apply]
    ext i
    simpa [intPoint] using hz i
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i, by simp [intPoint]⟩

theorem entryLattice_covolume :
    ZLattice.covolume (entryLattice e) = |LinearMap.det e.toLinearMap| := by
  let b := EuclideanSpace.basisFun ι ℝ
  let L := span ℤ (Set.range b.toBasis)
  have he : entryLattice e = L.map (e.toLinearMap.restrictScalars ℤ) := by
    ext x
    change e.symm x ∈ L ↔ ∃ y ∈ L, e y = x
    constructor
    · exact fun h => ⟨_,h,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
  rw [he,lattice_covolume_map, ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b.toBasis volume), measureReal_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis volume),
    measureReal_def,OrthonormalBasis.coe_toBasis,b.volume_parallelepiped,ENNReal.toReal_one,mul_one]

theorem entryLattice_ball_lower (v : ι → ℤ) {q : ℕ} {T : ℝ}
    (hq : 0 < q) (ht : (2 * q * cellHeightCost (Fintype.card ι))^2 ≤ T)
    (hd : |LinearMap.det e.toLinearMap| ≤ Real.sqrt T)
    (hm : ∀ z, z ≠ 0 → 1 ≤ ‖e (intPoint z)‖) :
    let d := Fintype.card ι
    let s := {z : ι → ℤ | ‖e (intPoint (v + q • z))‖ ≤ T}
    s.Finite ∧ (T/2)^d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      s.ncard * ((q:ℝ) ^ d * |LinearMap.det e.toLinearMap|) := by
  intro d s
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hmin : ∀ x ∈ entryLattice e, x ≠ 0 → 1 ≤ ‖x‖ := by
    intro x hx hn
    obtain ⟨z,rfl⟩ := (mem_entryLattice e).mp hx
    apply hm z
    rintro rfl
    exact hn (by simp [intPoint]; rfl)
  let f (z : ι → ℤ) := e (intPoint v) + (q:ℝ) • e (intPoint z)
  have hf : Function.Injective f := by
    intro a b h
    exact intPoint_injective (e.injective (smul_right_injective _ hq'.ne' (add_left_cancel h)))
  have he (z) : f z = e (intPoint (v + q • z)) := by
    unfold f
    rw [← map_smul, ← map_add]
    congr 1
    ext i
    simp [intPoint]
  have hs : f '' s = cosetRegion (entryLattice e) (e (intPoint v)) q (closedBall 0 T) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨by rw [he, mem_closedBall,dist_zero_right]; exact hz, _, (mem_entryLattice e).mpr ⟨z,rfl⟩,rfl⟩
    · rintro ⟨hx,y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := (mem_entryLattice e).mp hy
      refine ⟨z,?_,rfl⟩
      change ‖e (intPoint _)‖ ≤ T
      rw [← he]
      simpa [f] using hx
  have hfin := cosetRegion_finite (entryLattice e) (e (intPoint v)) hq' (isBounded_closedBall (x := 0) (r := T))
  rw [← hs] at hfin
  refine ⟨hfin.of_finite_image hf.injOn,?_⟩
  have h := lattice_coset_ball_lower (entryLattice e) hmin (e (intPoint v)) hq'
    (by simpa using ht) (by rwa [entryLattice_covolume])
  rw [← hs,Set.ncard_image_of_injective s hf, entryLattice_covolume] at h
  have hdim : finrank ℝ (EuclideanSpace ℝ ι) = d := by simp [d]
  rw [hdim] at h
  exact h

end
end Matrices
