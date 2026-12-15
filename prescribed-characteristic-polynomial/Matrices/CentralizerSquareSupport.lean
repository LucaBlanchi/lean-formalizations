module

public import Matrices.CentralizerSquareFinite
public import Matrices.AveragingDetBound
public import Matrices.AdelicAdditivePhysical
public import Matrices.CentralizerTameSquare

@[expose] public section

namespace Matrices.Prescribed.SquareData
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d : ℕ} (D : SquareData K a n d)
    {g h : LayerGroup n} {T : ℝ} 

theorem finiteMatrix_nsmul (m : ℕ) (e : Fin n ≃ Fin a × FiniteIndex K)
    (Y : Matrix (Fin a) (Fin a) (FinRing K)) :
    (finiteCoords e).matrix (m • Y) = m • (finiteCoords e).matrix Y := by
  apply Matrix.mulVec_injective
  funext x
  apply (finiteCoords e).u.injective
  rw [FinCoords.matrix_apply,Matrix.smul_mulVec,Matrix.smul_mulVec,map_nsmul,FinCoords.matrix_apply]

theorem finite_denominator {q : ℕ}
    (hg : LayerTest D.B T g) (hh : LayerTest D.B T h)
    (hgr : Representative q g) (hhr : Representative q h)
    (x : AdelicGL K a) (z : Fin d → RatAdele)
    (hY : blockLift D.U (x.val,z) ∈ physicalRegion g h T)
    {t : ℤ} (ht : (t:ℚ) = D.delta) :
    ∀ i j, (((q*t.natAbs : ℕ) : AdeleRing (𝓞 K) K) * x.val i j).2 ∈
      (additiveIntegralMap (𝓞 K) K).range := by
  let V := (finiteCoords D.e).matrix (adelicGLProduct K a x).2.val
  let S := (integralMatrixMap ℚ n).range
  have hw := D.finite_derivative hg hh x z hY
  have hz : (q • ((t : FinRing ℚ) • V)) ∈ S := by
    have H := S.mul_mem (S.mul_mem hgr.2.1 hw) hhr.2.2
    rw [←ht,map_intCast,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,g.2.inv_val,Matrix.one_mul,
      Matrix.mul_assoc,h.2.inv_val,Matrix.mul_one] at H
    exact H
  have hx : (q*t.natAbs) • V ∈ S := by
    have h' : (q • (t • V)) ∈ S := by
      rwa [←Int.cast_smul_eq_zsmul (R:=FinRing ℚ)]
    rw [mul_smul]
    cases t with
    | ofNat t => simpa using h'
    | negSucc t =>
      change q • (-((t.succ:ℕ):ℤ) • V) ∈ S at h'
      rw [neg_smul,natCast_zsmul,smul_neg] at h'
      exact S.neg_mem_iff.mp h'
  have hy : (q*t.natAbs) • (adelicGLProduct K a x).2.val ∈ (integralMatrixMap K a).range := by
    rw [←finiteMatrix_integral_iff D.e,finiteMatrix_nsmul]
    exact hx
  intro i j
  rw [←nsmul_eq_mul]
  exact (finiteIntegral_entries _).mp hy i j

end
end Matrices.Prescribed.SquareData

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module Polynomial Finset
open scoped ENNReal Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℝ} {D N : ℕ}

theorem centralizer_power_entry {A : Matrix ι ι ℝ} (hT : 1 ≤ T)
    (hi : (Fintype.card ι : ℝ) ≤ T) (hA : ∀ i j,|A i j| ≤ T)
    (k : ℕ) (i j : ι) : |(A^k) i j| ≤ T^(2*k) := by
  have ht := zero_le_one.trans hT
  induction k generalizing i j with
  | zero => rw [pow_zero,Matrix.one_apply]; split <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι,T^(2*k)*T := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul (ih i a) (hA a j) (abs_nonneg _) (by positivity)
      _ = (Fintype.card ι : ℝ)*(T^(2*k)*T) := by rw [sum_const,nsmul_eq_mul,card_univ]
      _ ≤ T*(T^(2*k)*T) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by rw [Nat.mul_succ,pow_add];ring

theorem centralizer_aeval_entry {A : Matrix ι ι ℝ} (hT : 1 ≤ T)
    (hi : (Fintype.card ι : ℝ) ≤ T) (hA : ∀ i j,|A i j| ≤ T) (hN : (N:ℝ)+1 ≤ T)
    {p : ℝ[X]} (hd : p.natDegree ≤ N) (hp : ∀ k ≤ N,|p.coeff k| ≤ T^D)
    (i j : ι) : |aeval A p i j| ≤ T^(D+2*N+1) := by
  have ht := zero_le_one.trans hT
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd) A,Matrix.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (N+1),T^(D+2*N) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Matrix.smul_apply,smul_eq_mul,abs_mul,pow_add]
      exact mul_le_mul (hp k hk') ((centralizer_power_entry hT hi hA k i j).trans
        (pow_le_pow_right₀ hT (by omega))) (abs_nonneg _) (by positivity)
    _ = ((N:ℝ)+1)*T^(D+2*N) := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
    _ ≤ T*T^(D+2*N) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [pow_succ',add_comm D]

theorem centralizer_deriv_entry {A : Matrix ι ι ℝ} (hT : 1 ≤ T)
    (hi : (Fintype.card ι : ℝ) ≤ T) (hA : ∀ i j,|A i j| ≤ T) (hN : (N:ℝ)+1 ≤ T)
    {p : ℝ[X]} (hd : p.natDegree ≤ N) (hp : ∀ k,|p.coeff k| ≤ T^D)
    (i j : ι) : |aeval A (derivative p) i j| ≤ T^(D+1+2*N+1) := by
  apply centralizer_aeval_entry hT hi hA hN ((natDegree_derivative_le p).trans (by omega))
  intro k hk
  rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1),pow_succ]
  exact mul_le_mul (hp _) ((add_le_add_left (by exact_mod_cast hk : (k:ℝ) ≤ N) _).trans hN)
    (by positivity) (by positivity)

end
end Matrices.Prescribed

namespace Matrices.Prescribed.SquareData
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d N D : ℕ} (H : SquareData K a n d)
    {g h : LayerGroup n} {T : ℝ} 

def archCost (N D : ℕ) := (D+1+2*N+1+1)*N

theorem det_entry_bound (hT : 1 ≤ T) (hn : n ≤ N)
    (ht : (n:ℝ) ≤ T) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j,|A i j| ≤ T^(D+1+2*N+1)) :
    |A.det| ≤ T^(archCost N D) := by
  have hp := zero_le_one.trans hT
  apply (matrix_abs_det_le_pow (entry_operator_bound (by positivity) hA)).trans
  unfold archCost
  rw [pow_mul,pow_succ' T (D+1+2*N+1)]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht (by positivity)) n).trans
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hT)) hn

abbrev realPoly := H.p.map (Int.castRingHom ℝ)
abbrev archConjugate (g : LayerGroup n) :=
  g.1.val * H.B.map (algebraMap ℚ ℝ) * g.1.inv

theorem archConjugate_bound (hg : LayerTest H.B T g) (i j) :
    |H.archConjugate g i j| ≤ T := by
  unfold archConjugate
  rw [show g.1.inv = g.1.val⁻¹ from (Matrix.inv_eq_left_inv g.1.inv_val).symm]
  exact (frob_entry _ i j).trans hg.1

theorem delta_bound (hg : LayerTest H.B T g) (hn : n ≤ N) (hT : 1 ≤ T)
    (ht : (N:ℝ)+1 ≤ T) (hd : H.p.natDegree ≤ N)
    (hp : ∀ k,|(H.p.coeff k : ℝ)| ≤ T^D) :
    |(H.delta:ℝ)| ≤ T^(archCost N D) := by
  have hnr : (n:ℝ) ≤ T := (show (n:ℝ) ≤ N from by exact_mod_cast hn).trans (by linarith)
  have he := H.delta_map (algebraMap ℚ ℝ) g.1
  have he' : (aeval (H.archConjugate g) (derivative H.realPoly)).det = (H.delta : ℝ) := by
    simpa [archConjugate,realPoly] using he
  rw [←he']
  refine det_entry_bound hT hn hnr (centralizer_deriv_entry hT (by simpa using hnr) (H.archConjugate_bound hg) ht
    (natDegree_map_le.trans hd) ?_)
  intro k
  simpa [coeff_map] using hp k

theorem product_det_bound {q : ℕ} (hg : LayerTest H.B T g) (hh : LayerTest H.B T h)
    (hgr : Representative q g) (hhr : Representative q h)
    (hn : n ≤ N) (hT : 1 ≤ T) (ht : (N:ℝ)+1 ≤ T) (h2 : 2*(n:ℝ) ≤ T)
    (hd : H.p.natDegree ≤ N) (hp : ∀ k,|(H.p.coeff k : ℝ)| ≤ T^D)
    (x : AdelicGL K a) (z : Fin d → RatAdele)
    (hY : blockLift H.U (x.val,z) ∈ physicalRegion g h T) :
    |(H.delta:ℝ)| * |(archAction (rationalCoords H.e) (adelicGLProduct K a x).1).val.det| ≤
      T^(archCost N D) := by
  let A := H.archConjugate g
  let B := H.archConjugate h
  let Y := physicalReal g h (blockLift H.U (x.val,z))
  let Z := g.1.val * (archAction (rationalCoords H.e) (adelicGLProduct K a x).1).val * h.1.inv
  have he := blockLift_local_divided (RingHom.fst ℝ (FinRing ℚ)) H.U H.ker H.ran x.val z
    g.1 h.1 H.realPoly (H.ann_map _) (H.ann_map _)
  have hz : (Matrix.of (blockLift H.U (x.val,0))).map (RingHom.fst ℝ (FinRing ℚ)) =
      (archAction (rationalCoords H.e) (adelicGLProduct K a x).1).val :=
    (blockLift_arch_component H.U x.val).trans
      (archFirst_action H.e H.U H.first (adelicGLProduct K a x).1)
  dsimp only at he
  rw [hz] at he
  have he' : (aeval (fromBlocks A Y 0 B) H.realPoly).toBlocks₁₂ =
      aeval A (derivative H.realPoly) * Z := he
  have hd' : |(aeval (fromBlocks A Y 0 B) H.realPoly).toBlocks₁₂.det| =
      |(H.delta:ℝ)| * |(archAction (rationalCoords H.e) (adelicGLProduct K a x).1).val.det| := by
    rw [he',Matrix.det_mul,abs_mul,H.delta_map]
    simp [Z,Matrix.det_mul,abs_mul,hgr.1,hhr.1]
  rw [←hd']
  apply det_entry_bound hT hn (by linarith)
  have ha : ∀ i j, |(fromBlocks A Y 0 B) i j| ≤ T := by
    rintro (i|i) (j|j)
    · exact H.archConjugate_bound hg i j
    · exact hY.1 i j
    · simpa using zero_le_one.trans hT
    exact H.archConjugate_bound hh i j
  intro i j
  have hp' : ∀ k,|H.realPoly.coeff k| ≤ T^D := by simpa [realPoly,coeff_map] using hp
  exact (centralizer_aeval_entry hT (by simpa [two_mul] using h2) ha ht
    (natDegree_map_le.trans hd) (fun k _ => hp' k) (Sum.inl i) (Sum.inr j)).trans
    (pow_le_pow_right₀ hT (by omega))

end
end Matrices.Prescribed.SquareData
namespace Matrices.Prescribed.SquareData
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d N D : ℕ} (H : SquareData K a n d)
    {g h : LayerGroup n} {T : ℝ} 

theorem physical_support {q : ℕ} (hq : 0 < q) (hqT : (q:ℝ) ≤ T^D)
    (hg : LayerTest H.B T g) (hh : LayerTest H.B T h)
    (hgr : Representative q g) (hhr : Representative q h)
    (hn : n ≤ N) (hT : 1 ≤ T) (ht : (N:ℝ)+1 ≤ T) (h2 : 2*(n:ℝ) ≤ T)
    (hd : H.p.natDegree ≤ N) (hp : ∀ k,|(H.p.coeff k : ℝ)| ≤ T^D)
    (x : AdelicGL K a) (z : Fin d → RatAdele)
    (hY : blockLift H.U (x.val,z) ∈ physicalRegion g h T) :
    CentralizerSupport x T (archCost N D) (D+archCost N D : ℕ) := by
  obtain ⟨t,ht'⟩ := H.delta_int hg
  have ht0 : t ≠ 0 := by
    intro heq
    apply H.delta_ne
    rw [←ht',heq,Int.cast_zero]
  have hdt : |(H.delta:ℝ)| = (t.natAbs:ℝ) := by
    rw [←ht'];simp
  have ha : 1 ≤ |(H.delta:ℝ)| := by
    rw [hdt]
    exact_mod_cast Int.natAbs_pos.mpr ht0
  constructor
  · rw [archAction_det (rationalCoords H.e),Real.rpow_natCast]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (H.product_det_bound hg hh hgr hhr hn hT ht h2 hd hp x z hY)
    exact le_mul_of_one_le_left (abs_nonneg _) ha
  refine ⟨q*t.natAbs,Nat.mul_pos hq (Int.natAbs_pos.mpr ht0),?_,
    H.finite_denominator hg hh hgr hhr x z hY ht'⟩
  rw [Nat.cast_mul,←hdt,Real.rpow_natCast,pow_add]
  exact mul_le_mul hqT (H.delta_bound hg hn hT ht hd hp) (abs_nonneg _)
    (by have := zero_le_one.trans hT;positivity)

end
end Matrices.Prescribed.SquareData

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

def physicalMass (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :=
  layerVolume g⁻¹ ^ m * layerVolume h ^ n * ENNReal.ofReal (2*T)^(n*m)

def physicalDensity (U : RationalBlockSplit K a b d n m) (g : LayerGroup n) (h : LayerGroup m)
    (T : ℝ) (x : Rect a b (AdeleRing (𝓞 K) K)) :=
  (physicalMass g h T)⁻¹ * blockDensity U (physicalTest g h T) x

theorem physicalMass_ne_top (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    physicalMass g h T ≠ ∞ := by
  rw [physicalMass,←physicalGL_volume,←physicalGL_volume]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (adelicImageVolume_ne_top _))
    (ENNReal.pow_ne_top (adelicImageVolume_ne_top _))) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem physicalMass_ne_zero (g : LayerGroup n) (h : LayerGroup m) {T : ℝ} (hT : 0 < T) :
    physicalMass g h T ≠ 0 := by
  rw [physicalMass,←physicalGL_volume,←physicalGL_volume]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (adelicImageVolume_ne_zero _))
    (pow_ne_zero _ (adelicImageVolume_ne_zero _))) (pow_ne_zero _ (by positivity))

theorem physicalDensity_measurable (U : RationalBlockSplit K a b d n m)
    (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    Measurable (physicalDensity U g h T) :=
  measurable_const.mul (blockDensity_measurable U (physicalTest_measurable g h T))

theorem physicalDensity_probability (U : RationalBlockSplit K a b d n m)
    (g : LayerGroup n) (h : LayerGroup m) {T : ℝ} (hT : 0 < T) :
    (∫⁻ x, physicalDensity U g h T x ∂additiveGrid (Fin a) (Fin b) (additiveAdeleHaar (𝓞 K) K)) = 1 := by
  unfold physicalDensity
  rw [lintegral_const_mul _ (blockDensity_measurable U (physicalTest_measurable g h T)),
    blockDensity_integral U (physicalTest_measurable g h T),physicalTest_integral]
  exact ENNReal.inv_mul_cancel (physicalMass_ne_zero g h hT) (physicalMass_ne_top g h T)

theorem physicalDensity_support (U : RationalBlockSplit K a b d n m)
    {g : LayerGroup n} {h : LayerGroup m} {T : ℝ} {x : Rect a b (AdeleRing (𝓞 K) K)}
    (hx : physicalDensity U g h T x ≠ 0) : ∃ z, blockLift U (x,z) ∈ physicalRegion g h T := by
  obtain ⟨z,hz⟩ := blockDensity_support U (F:=physicalTest g h T) (Y:=x)
    (fun h => hx (by rw [physicalDensity,h,mul_zero]))
  refine ⟨z,?_⟩
  by_contra h
  exact hz (Set.indicator_of_notMem h _)

end
end Matrices.Prescribed
