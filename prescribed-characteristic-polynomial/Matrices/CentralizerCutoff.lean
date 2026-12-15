module

public import Matrices.CentralizerLocalBound

@[expose] public section

namespace Matrices
open NumberField NumberField.InfinitePlace IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_clear (g : AdelicGL K n) (q : ℕ) (hq : 0 < q) :
    ∃ h : AdelicGL K n,
      h.val = (q : AdeleRing (𝓞 K) K) • g.val ∧ adelicAdditiveModule h = adelicAdditiveModule g := by
  let u := Units.mk0 (q:K) (by exact_mod_cast hq.ne')
  let d := additiveDiag (n:=n) (fun _ => u)
  let a := principalGLMap (𝓞 K) K n d
  refine ⟨a * g,?_,?_⟩
  · have hh : a.val = diagonal (fun _ => (q:AdeleRing (𝓞 K) K)) := by
      ext i j
      change algebraMap K (AdeleRing (𝓞 K) K) (diagonal (fun _ : Fin n => (q:K)) i j) = _
      by_cases hj : i = j <;> simp [hj]
    rw [Units.val_mul,hh]
    ext i j
    rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  rw [map_mul,show adelicAdditiveModule a = 1 from adelicAdditiveModule_principal ⟨a,d,rfl⟩,one_mul]

theorem centralizer_clear_arch (g h : AdelicGL K n) (q : ℕ)
    (he : h.val = (q : AdeleRing (𝓞 K) K) • g.val) :
    additiveArchDet (adelicGLProduct K n h).1 =
      (q:ℝ≥0∞)^(n*Module.finrank ℚ K) * additiveArchDet (adelicGLProduct K n g).1 := by
  rw [←centralizer_archdet h,←centralizer_archdet g]
  let e : AdeleRing (𝓞 K) K →+* mixedEmbedding.mixedSpace K := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp
    (RingHom.fst _ (FiniteAdeleRing (𝓞 K) K))
  have hd : (additiveArchUnit (GeneralLinearGroup.det h)).val =
      ((q:mixedEmbedding.mixedSpace K)^n) * (additiveArchUnit (GeneralLinearGroup.det g)).val := by
    change e h.val.det = _ * e g.val.det
    rw [he,det_smul,Fintype.card_fin,map_mul,map_pow,map_natCast]
  rw [hd]
  let z := (additiveArchUnit (GeneralLinearGroup.det g)).val
  have hr (i : RealPlaces K) :
      ‖(((q:mixedEmbedding.mixedSpace K)^n)*z).1 i‖ = (q:ℝ)^n * ‖z.1 i‖ := by
    change ‖((q:ℝ)^n)*(z.1 i)‖ = _
    rw [norm_mul,norm_pow,Real.norm_natCast]
  have hc (i : ComplexPlaces K) :
      ‖(((q:mixedEmbedding.mixedSpace K)^n)*z).2 i‖ = (q:ℝ)^n * ‖z.2 i‖ := by
    change ‖((q:ℂ)^n)*(z.2 i)‖ = _
    rw [norm_mul,norm_pow,Complex.norm_natCast]
  change additiveArchWeight ((q:mixedEmbedding.mixedSpace K)^n*z) = _ * additiveArchWeight z
  unfold additiveArchWeight
  simp_rw [hr,hc,ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg q) n),
    ENNReal.ofReal_pow (Nat.cast_nonneg q),ENNReal.ofReal_natCast,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
  rw [pow_mul,←card_add_two_mul_card_eq_rank,pow_add,pow_mul]
  exact mul_mul_mul_comm _ _ _ _

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_q_unit (v : HeightOneSpectrum (𝓞 K)) {q : ℕ} (hq : 0 < q)
    (hv : q < ringChar (𝓞 K ⧸ v.asIdeal)) :
    Valued.v (q : v.adicCompletion K) = 1 := by
  have hh : (q:𝓞 K) ∉ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff
      (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 K ⧸ v.asIdeal))]
    exact fun h => hv.not_ge (Nat.le_of_dvd hq h)
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K),
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hh
  change ¬Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (q:𝓞 K))) < 1 at hh
  rw [map_natCast,map_natCast] at hh
  apply le_antisymm _ (le_of_not_gt hh)
  exact (HeightOneSpectrum.mem_adicCompletionIntegers ..).mp
    (natCast_mem (v.adicCompletionIntegers K).toSubring q)

theorem centralizer_inverse_integral (v : HeightOneSpectrum (𝓞 K)) (g : AdelicGL K n)
    (hi : ∀ i j, (g.val i j).2 v ∈ v.adicCompletionIntegers K)
    (hs : g.val.det ∉ additiveSmall v) :
    additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v) := by
  refine ⟨hi,?_⟩
  let A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) :=
    .of fun i j => ⟨_,hi i j⟩
  let e : AdeleRing (𝓞 K) K →+* v.adicCompletion K := additiveEval (.inr v)
  let f : v.adicCompletionIntegers K →+* v.adicCompletion K :=
    (v.adicCompletionIntegers K).toSubring.subtype
  have he : f.mapMatrix A = e.mapMatrix g.val := rfl
  have hAdj : g.val.adjugate = g.val.det • g.inv := by
    calc
      _ = g.inv * (g.val * g.val.adjugate) := by rw [← mul_assoc,g.inv_val,one_mul]
      _ = _ := by rw [mul_adjugate,Matrix.mul_smul,mul_one]
  have hm := (f.map_adjugate A).trans (by rw [he,← e.map_adjugate,hAdj])
  intro i j
  have ha : e (g.val.det * g.inv i j) ∈ v.adicCompletionIntegers K := by
    have hh : f (A.adjugate i j) = e (g.val.det * g.inv i j) :=
      congrArg (fun M => M i j) hm
    rw [←hh]
    exact (A.adjugate i j).property
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,map_mul,map_mul] at ha
  have hd : 1 ≤ Valued.v (e g.val.det) := le_of_not_gt hs
  exact (HeightOneSpectrum.mem_adicCompletionIntegers ..).mpr
    ((le_mul_of_one_le_left bot_le hd).trans ha)

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_square_cutoff (g : AdelicGL K n)
    (q : ℕ) (hq : 0 < q)
    (hi : ∀ i j, ((q : AdeleRing (𝓞 K) K) * g.val i j).2 ∈ (additiveIntegralMap (𝓞 K) K).range)
    (v : HeightOneSpectrum (𝓞 K)) (hv : q < ringChar (𝓞 K ⧸ v.asIdeal))
    (hsmall : (q:ℝ≥0∞)^(n*Module.finrank ℚ K) * additiveArchDet (adelicGLProduct K n g).1 <
      (v.asIdeal.absNorm:ℝ≥0∞) * ENNReal.ofReal (adelicAdditiveModule g)) :
    additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v) := by
  obtain ⟨h,he,ht⟩ := centralizer_clear g q hq
  have hh : ∀ i j, (h.val i j).2 ∈ (additiveIntegralMap (𝓞 K) K).range := by
    intro i j
    rw [he,Matrix.smul_apply,smul_eq_mul]
    exact hi i j
  let e : AdeleRing (𝓞 K) K →+* v.adicCompletion K := additiveEval (.inr v)
  have heq : Valued.v (e (q : AdeleRing (𝓞 K) K)) = 1 := by
    rw [map_natCast]
    exact centralizer_q_unit v hq hv
  apply centralizer_inverse_integral v g
  · intro i j
    have hu := additive_finite_membership.mp (hi i j) v
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hu ⊢
    change Valued.v (e ((q:AdeleRing (𝓞 K) K) * g.val i j)) ≤ 1 at hu
    rw [map_mul,map_mul,heq,one_mul] at hu
    exact hu
  intro hs
  have hhs : h.val.det ∈ additiveSmall v := by
    change Valued.v (e h.val.det) < 1
    rw [he,det_smul,map_mul,map_mul,map_pow,map_pow,heq,one_pow,one_mul]
    exact hs
  have hl := centralizer_matrix_loss v h hh hhs
  rw [ht,centralizer_clear_arch g h q he] at hl
  exact hsmall.not_ge hl

theorem centralizer_square_cutoff_pow (g : AdelicGL K n)
    (q : ℕ) (hq : 0 < q)
    (hi : ∀ i j, ((q : AdeleRing (𝓞 K) K) * g.val i j).2 ∈ (additiveIntegralMap (𝓞 K) K).range)
    {T A B C : ℝ} (hT : 1 ≤ T) (hden : (q:ℝ) ≤ T^C)
    (ha : additiveArchDet (adelicGLProduct K n g).1 ≤ ENNReal.ofReal (T^A))
    (ht : T^(-2*B) ≤ adelicAdditiveModule g)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : T^(max C (C*(n*Module.finrank ℚ K:ℕ)+A+2*B)) < (ringChar (𝓞 K ⧸ v.asIdeal):ℝ)) :
    additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v) := by
  have hp : 0 < T := by linarith
  have hqv := hden.trans_lt ((Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _)).trans_lt hv)
  apply centralizer_square_cutoff g q hq hi v (by exact_mod_cast hqv)
  let d := n*Module.finrank ℚ K
  have hx : T^(C*(d:ℝ)+A+2*B) < (v.asIdeal.absNorm:ℝ) :=
    ((Real.rpow_le_rpow_of_exponent_le hT (le_max_right _ _)).trans_lt hv).trans_le
      (Nat.cast_le.mpr (centralizer_residue_le v))
  have hr : (q:ℝ)^d * T^A < (v.asIdeal.absNorm:ℝ) * adelicAdditiveModule g := by
    calc
      _ ≤ (T^C)^d * T^A := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hden d) (by positivity)
      _ = T^(C*(d:ℝ)+A+2*B) * T^(-2*B) := by
        rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
        congr 1
        ring
      _ < _ := (mul_lt_mul_of_pos_right hx (by positivity)).trans_le
        (mul_le_mul_of_nonneg_left ht (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_right ha _)
  have he := (ENNReal.ofReal_lt_ofReal_iff (by exact (by positivity : 0 ≤ (q:ℝ)^d * T^A).trans_lt hr)).mpr hr
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow
    (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at he
  exact he

end
end Matrices
