module

public import Matrices.LineSieve

@[expose] public section


namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section

def lineMatrixCost (n : ℕ) (C : ℝ) : ℝ :=
  (2 * (1 + lineCellFactor n * C))^(n^2-n+1) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (FlagEntry (flagLevel (lineSizes n)))) 1)

theorem lineMatrixCost_nonneg (n : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ lineMatrixCost n C := by
  have := lineCellFactor_nonneg n
  unfold lineMatrixCost
  positivity

theorem line_matrix_bound {n : ℕ} (hn : 2 ≤ n) {C T : ℝ} (hT : 0 ≤ T)
    (v : Fin n → ℤ) (hv : PrimitiveVector v) (hM : orthogonalLastMinimum v ≤ C*T)
    (s : Set (Matrix (Fin n) (Fin n) ℤ))
    (hs : ∀ A ∈ s, ∃ k : ℤ,A *ᵥ v = k • v)
    (hb : ∀ A ∈ s, frob (A.map (Int.castRingHom ℝ)) ≤ T) :
    s.Finite ∧ (s.ncard : ℝ) ≤ lineMatrixCost n C * T^(n^2-n+1) / ‖euclideanIntVector v‖^n := by
  let m := lineSizes n
  have hm : m 0 = 1 := rfl
  have hm' : ∑ i,m i = n := by
    rw [Fin.sum_univ_two]
    change 1 + (n-1) = n
    omega
  obtain ⟨e,f,hd,hr,hf,he⟩ := line_entry_chart hn m hm hm' v hv
  have hi : Set.InjOn f s := hf.mono (show s ⊆ {A | ∃ k : ℤ,A *ᵥ v = k • v} from hs)
  let T' := (1 + lineCellFactor n * C) * T
  have hu := hr.trans (mul_le_mul_of_nonneg_left hM (lineCellFactor_nonneg n))
  have ht' : ((1 : ℕ):ℝ) * latticeCellRadius (entryLattice e) ≤ T' := by
    rw [Nat.cast_one,one_mul]
    unfold T'
    linarith
  have hpos := latticeCellRadius_nonneg (entryLattice e)
  have ht : T ≤ T' := by unfold T'; linarith
  obtain ⟨hfin,hb'⟩ := entry_residue_upper e (q := 1) (by decide) {0} ht' (f '' s) (by
    rintro _ ⟨A,hA,rfl⟩
    exact (he A (hs A hA)).1.trans_le ((hb A hA).trans ht)) (fun _ _ =>
      Finset.mem_singleton.mpr (Subsingleton.elim _ _))
  have hdim : Fintype.card (FlagEntry (flagLevel m)) = n^2-n+1 :=
    (line_entry_card m hm).trans (congrArg (fun x : ℕ => x^2-x+1) hm')
  rw [hi.ncard_image,hd,hdim,Finset.card_singleton,Nat.cast_one,one_pow,div_one,one_mul] at hb'
  refine ⟨hfin.of_finite_image hi,hb'.trans_eq ?_⟩
  unfold lineMatrixCost
  dsimp only [m,T']
  rw [← mul_assoc (2:ℝ),mul_pow]
  ring

theorem line_shell_count {n : ℕ} (hn : 2 ≤ n) {C T R Y : ℝ} (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hR : 0 < R) (V : Finset (Fin n → ℤ)) (hcard : (V.card:ℝ) ≤ R^n*Y)
    (hv : ∀ v ∈ V, PrimitiveVector v)
    (hV : ∀ v ∈ V, R ≤ ‖euclideanIntVector v‖)
    (hM : ∀ v ∈ V, orthogonalLastMinimum v ≤ C*T)
    (s : (Fin n → ℤ) → Set (Matrix (Fin n) (Fin n) ℤ))
    (hs : ∀ v ∈ V, ∀ A ∈ s v, ∃ k : ℤ,A *ᵥ v = k • v)
    (hb : ∀ v ∈ V, ∀ A ∈ s v, frob (A.map (Int.castRingHom ℝ)) ≤ T) :
    (∑ v ∈ V, ((s v).ncard : ℝ)) ≤ lineMatrixCost n C * T^(n^2-n+1) * Y := by
  have hp := lineMatrixCost_nonneg n hC
  have h (v) (hmem : v ∈ V) : ((s v).ncard : ℝ) ≤ lineMatrixCost n C * T^(n^2-n+1) / R^n := by
    have hu := line_matrix_bound hn hT v (hv v hmem) (hM v hmem) (s v) (hs v hmem) (hb v hmem)
    exact hu.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hR.le (hV v hmem) n))
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [mul_comm _ Y,mul_assoc,mul_div_cancel₀ _ (pow_pos hR n).ne',mul_comm]

end
end Matrices
