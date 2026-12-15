module

public import Matrices.WeightedCube
public import Matrices.LatticeFiberSum
public import Matrices.TwoBlockAverageBound

@[expose] public section


namespace Matrices
open MeasureTheory Submodule Metric Module Matrix
open scoped ENNReal
noncomputable section

def primaryFiberConstant (k l : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (orbitCountConstant k) *
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (k*l-k))) 1)

theorem primaryFiberConstant_ne_top (k l : ℕ) : primaryFiberConstant k l ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

private theorem unit_closedBall_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hd : finrank ℝ E = n) :
    volume (closedBall (0 : E) 1) = volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  subst n
  rw [← ((stdOrthonormalBasis ℝ E).measurePreserving_repr_symm).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, LinearIsometryEquiv.preimage_closedBall]
  simp

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B : Matrix ι ι ℚ} {C : Matrix κ κ ℚ}
    {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} {L : ℝ} {f : Polynomial ℚ} {m : ℕ}
local notation "Br" => realMatrixCast B
local notation "Cr" => realMatrixCast C

theorem primary_block_average
    (hf : Irreducible f) (hB : B.charpoly = f) (hC : C.charpoly = f ^ (m+1))
    (hb : Br ∈ integralBlock ι ι) (hc : Cr ∈ integralBlock κ κ)
    (hR : IsUnit R.det) (hS : IsUnit S.det) (hL : 1 ≤ L) (h : frob (R * Br * R⁻¹) ≤ L)
    (A : Set (Matrix ι κ ℤ))
    (ha : ∀ Z ∈ A, minpoly ℚ (fromBlocks B (Z.map (Int.castRingHom ℚ)) 0 C) = f ^ (m+2)) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ, A.indicator (fun Z =>
      frobIndicator L (R * (Z.map (Int.cast : ℤ → ℝ) + sylvester Br Cr X) * S)) Z
        ∂matrixVolume ι κ) ≤
    ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
      (primaryFiberConstant (Fintype.card ι) (Fintype.card κ) *
        ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ +
          Fintype.card ι * (Fintype.card ι - 1)/2)) := by
  classical
  by_cases hn : A.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨Z₀,hZ₀⟩ := hn
  let k := Fintype.card ι
  let l := Fintype.card κ
  let e := weightedMatrixEquiv hR hS
  let Γ := weightedBlockLattice e
  let P := sylvesterImage e Br Cr
  let F := weightedSylvesterMap e Br Cr
  let d := weightedBlockEquiv e
  let U := d '' A
  let M := orbitCountConstant k * L ^ (k + k*(k-1)/2)
  let G (x : EuclideanSpace ℝ (κ × ι)) := ∑' a : Γ, U.indicator (fun a =>
    (closedBall 0 L).indicator (fun _ => (1 : ℝ≥0∞)) (a.val + (F x : EuclideanSpace ℝ (κ × ι)))) a
  have hk : f.natDegree = k := by rw [← hB, Matrix.charpoly_natDegree_eq_dim]
  have hL0 := zero_le_one.trans hL
  have hdim := (primary_real_sylvester_orbit e hf hB hC (ha Z₀ hZ₀)).2
  rw [hk] at hdim
  have hp : finrank ℝ P + k = k*l := by
    have hp' := P.finrank_add_finrank_orthogonal
    change finrank ℝ Pᗮ = k at hdim
    rw [hdim] at hp'
    exact hp'.trans (by simp [k,l,Nat.mul_comm])
  have hcast (Z : Matrix ι κ ℤ) :
      realMatrixCast (Z.map (Int.castRingHom ℚ)) = Z.map (Int.cast : ℤ → ℝ) := by
    ext; simp [realMatrixCast]
  have hcount : (∫⁻ x in e '' matrixCube ι κ, G x) ≤ ENNReal.ofReal M *
      (ENNReal.ofReal L ^ finrank ℝ P * volume (closedBall (0 : P) 1)) := by
    apply lattice_fiber_sum Γ IsZLattice.span_top F (weightedSylvesterMap_surjective e Br Cr)
      (weightedSylvesterMap_integral e Br Cr hb hc) (weightedCube_fundamental e) hL0 U
    rintro _ ⟨Z,hZ,rfl⟩ hy s hs
    have hz : realMatrixCast (Z.map (Int.castRingHom ℚ)) ∈ integralBlock ι κ := by
      rw [hcast]
      exact (integralBlockEquiv ι κ Z).property
    have hy' : ‖sylvesterProjection e Br Cr (realMatrixCast (Z.map (Int.castRingHom ℚ)))‖ ≤ L := by
      rw [hcast]
      exact hy
    have ht := primary_weighted_lattice_count hR hS hf hB hC (ha Z hZ) hb hc hz hL h hy' s hs
    rw [hk] at ht
    exact ht
  have hg (X : Matrix ι κ ℝ) : G (e X) = ∑' Z : Matrix ι κ ℤ, A.indicator (fun Z =>
      frobIndicator L (R * (Z.map (Int.cast : ℤ → ℝ) + sylvester Br Cr X) * S)) Z := by
    unfold G
    rw [← d.tsum_eq]
    apply tsum_congr
    intro Z
    have hh : d Z ∈ U ↔ Z ∈ A := by
      constructor
      · rintro ⟨W,hw,he⟩
        exact d.injective he ▸ hw
      · exact fun hz => ⟨_,hz,rfl⟩
    by_cases hz : Z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hh.mpr hz)]
      change (closedBall 0 L).indicator (fun _ => (1 : ℝ≥0∞))
        (e (Z.map (Int.cast : ℤ → ℝ)) + e (sylvester Br Cr (e.symm (e X)))) = _
      rw [e.symm_apply_apply, ← map_add]
      simp only [Set.indicator, mem_closedBall_zero_iff, e, weightedMatrixEquiv_norm,
        frobIndicator, Set.mem_ofPred_eq]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hh.mp hz)]
  simp_rw [← hg]
  rw [weightedMatrix_lintegral hR hS G]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine hcount.trans (le_of_eq ?_)
  have he : finrank ℝ P = k*l-k := by omega
  rw [unit_closedBall_volume he, show M = orbitCountConstant k * L ^ (k+k*(k-1)/2) from rfl, ENNReal.ofReal_mul
    (show 0 ≤ orbitCountConstant k by unfold orbitCountConstant; positivity),
    ENNReal.ofReal_pow hL0, primaryFiberConstant,
    show Fintype.card ι * Fintype.card κ + Fintype.card ι * (Fintype.card ι - 1)/2 =
      (k+k*(k-1)/2) + finrank ℝ P by change k*l+k*(k-1)/2 = _; omega,
    pow_add (ENNReal.ofReal L) (k+k*(k-1)/2) (finrank ℝ P)]
  ac_rfl

end
end Matrices
