module

public import Matrices.LineEntryData

@[expose] public section


namespace Matrices
open Matrix Module Submodule Polynomial MeasureTheory Metric Real
noncomputable section

def lineCellFactor (n : ℕ) := cellLastFactor (n^2-n+1) * lineLastFactor n

theorem lineCellFactor_nonneg (n : ℕ) : 0 ≤ lineCellFactor n := by
  unfold lineCellFactor cellLastFactor lineLastFactor
  positivity

theorem line_entry_chart {n : ℕ} (hn : 2 ≤ n) (m : Fin 2 → ℕ)
    (hm : m 0 = 1) (hs : ∑ i,m i = n)
    (v : Fin n → ℤ) (hv : PrimitiveVector v) :
    ∃ (e : EuclideanSpace ℝ (FlagEntry (flagLevel m)) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry (flagLevel m)))
      (f : Matrix (Fin n) (Fin n) ℤ → FlagEntry (flagLevel m) → ℤ),
      |LinearMap.det e.toLinearMap| = ‖euclideanIntVector v‖^n ∧
      latticeCellRadius (entryLattice e) ≤ lineCellFactor n * orthogonalLastMinimum v ∧
      Set.InjOn f {A | ∃ k : ℤ,A *ᵥ v = k • v} ∧
      ∀ A, (∃ k : ℤ,A *ᵥ v = k • v) →
        ‖e (intPoint (f A))‖ = frob (A.map (Int.castRingHom ℝ)) ∧
        (FullJointGalois m (fun i => (entryDiagonal m (f A) i).charpoly) →
          FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) := by
  subst n
  let F : Fin 1 → RatSpace (∑ i,m i) := fun _ => integerLine v
  obtain ⟨γ,hγ,ha⟩ := line_flag_coordinates m hm hv
  let R := qrUpper (integralGLMap _ γ).val
  let A := flagEntryTransport (flagLevel m) R R⁻¹
  have hn' : 1 + m 1 = ∑ i,m i := by rw [Fin.sum_univ_two,hm]
  have hm' : ∀ i, 0 < m i := by
    intro i
    fin_cases i
    · change 0 < m 0; omega
    · change 0 < m 1; omega
  have hdet : |LinearMap.det A.toEuclideanLin| = ‖euclideanIntVector v‖^(∑ i,m i) := by
    rw [toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    apply (flagEntry_chain_det m γ (flagExtension F) hγ).trans
    rw [chainHeight,Fintype.prod_unique]
    change rationalHeight (flagExtension F (Fin.succ (0:Fin 1)).val) ^ (m 0 + m 1) = _
    rw [flagExtension_inner,show F 0 = integerLine v by rfl,hv.line_height,hm,hn']
  have hp : 0 < ‖euclideanIntVector v‖ := (rationalHeight_pos _).trans_eq hv.line_height
  have hu := abs_ne_zero.mp (hdet.trans_ne (pow_pos hp _).ne')
  let e := (A.toEuclideanLin.equivOfDetNeZero hu).toContinuousLinearEquiv
  have he (z) : ‖e (intPoint z)‖ =
      frob ((flagIntMatrix (flagLevel m) γ z).map (Int.castRingHom ℝ)) :=
    (flagIntMatrix_norm (flagLevel_mono m) γ z).symm
  let f := conjugatedEntry (flagLevel m) γ
  have hf (Y : OrderedSquare m ℤ) (hy : ∃ k : ℤ,Y *ᵥ v = k • v) :
      flagIntMatrix (flagLevel m) γ (f Y) = Y :=
    flagIntMatrix_conjugatedEntry _ _ _ ((ha Y).mp hy)
  refine ⟨e,f,hdet,?_,?_,?_⟩
  · have hh := line_entry_radius hn hv _ γ ha e he
    rw [line_entry_card m hm] at hh
    exact hh
  · exact fun Y hY Z hZ h => (hf Y hY).symm.trans
      ((congrArg (flagIntMatrix (flagLevel m) γ) h).trans (hf Z hZ))
  · intro Y hY
    refine ⟨by rw [he,hf Y hY],fun hg => ?_⟩
    let g (i) := (entryDiagonal m (f Y) i).charpoly.map (Int.castRingHom ℚ)
    have hd (i) : (g i).natDegree = m i := by
      unfold g
      rw [(Matrix.charpoly_monic _).natDegree_map,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
    have hn1 : m 1 = (∑ i,m i) - 1 := by omega
    have hme : (![1,(∑ i,m i)-1] : Fin 2 → ℕ) = m := by
      funext i
      fin_cases i
      · exact hm.symm
      · exact hn1.symm
    refine ⟨g,(Matrix.charpoly_monic _).map _,(hd 0).trans hm,(Matrix.charpoly_monic _).map _,
      (hd 1).trans hn1,?_,?_⟩
    · rw [Matrix.charpoly_map,← hf Y hY,flagEntry_charpoly m hm',Fin.prod_univ_two,Polynomial.map_mul]
      rfl
    · rw [hme]
      exact ⟨_,fun _ => rfl,hg⟩

end
end Matrices
