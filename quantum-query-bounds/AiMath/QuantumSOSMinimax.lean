module

public import AiMath.QuantumSOSBipolar
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual normalized dual of the finite SOS cone. -/
def normalizedSOSDual (V : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {l | (∀ p, isSOS V p → 0 ≤ pairing l p) ∧ absoluteMass l=1}

 theorem normalizedSOSDual_isCompact (V : Submodule ℝ (ι → ℝ)) :
    IsCompact (normalizedSOSDual V) := by
  have hd : IsClosed {l : ι → ℝ | ∀ p, isSOS V p → 0 ≤ pairing l p} := by
    have he : {l : ι → ℝ | ∀ p, isSOS V p → 0 ≤ pairing l p} =
        ⋂ p : {p : ι → ℝ // isSOS V p}, {l | 0 ≤ pairing l p.1} := by
      ext l
      simp
    rw [he]
    apply isClosed_iInter
    intro p
    exact isClosed_le continuous_const (by unfold pairing; fun_prop)
  have hn : IsClosed {l : ι → ℝ | absoluteMass l=1} :=
    isClosed_eq (by unfold absoluteMass; fun_prop) continuous_const
  have hc : IsClosed (normalizedSOSDual V) := hd.inter hn
  have hb : IsCompact (Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hb.of_isClosed_subset hc
  intro l hl i _
  apply abs_le.mp
  have hi : |l i| ≤ absoluteMass l :=
    Finset.single_le_sum (fun j _ => abs_nonneg (l j)) (Finset.mem_univ i)
  rwa [hl.2] at hi

 theorem normalizedSOSDual_nonempty [Nonempty ι] (V : Submodule ℝ (ι → ℝ)) :
    (normalizedSOSDual V).Nonempty := by
  let i : ι := Classical.arbitrary ι
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro p hp
    simpa [pairing,Pi.single_apply] using isSOS_nonneg V p hp i
  · simp [absoluteMass,Pi.single_apply,apply_ite]

 theorem negativeMass_smul_nonneg (l : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    negativeMass (c • l)=c*negativeMass l := by
  unfold negativeMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change max 0 (-(c*l i))=c*max 0 (-l i)
  calc
    max 0 (-(c*l i))=max (c*0) (c*(-l i)) := by simp
    _ = c*max 0 (-l i) := (mul_max_of_nonneg 0 (-l i) hc).symm

 theorem absoluteMass_smul_nonneg (l : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    absoluteMass (c • l)=c*absoluteMass l := by
  simp [absoluteMass,abs_mul,abs_of_nonneg hc,Finset.mul_sum]

 theorem pairing_smul_left (l p : ι → ℝ) (c : ℝ) :
    pairing (c • l) p=c*pairing l p := by
  simp [pairing,Finset.mul_sum,mul_assoc]

 theorem isSOS_one (V : Submodule ℝ (ι → ℝ)) (h : (fun _ => (1:ℝ)) ∈ V) :
    isSOS V (fun _ => 1) := by
  refine ⟨1,fun _ => (fun _ => 1),fun _ => h,?_⟩
  simp

/-- Actual SOS minimax: an attained normalized dual witness gives both an
achievable uniform error for every Boolean function and an obstruction to
any smaller common error. No cone duality or attainment is assumed. -/
theorem sos_minimax_witness [Nonempty ι] (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P)
    (hone : (fun _ => (1:ℝ)) ∈ LinearMap.range P.mulVecLin) :
    ∃ l ∈ normalizedSOSDual (LinearMap.range P.mulVecLin),
      universalApproximation (isSOS (LinearMap.range P.mulVecLin)) (negativeMass l) ∧
      ∀ e, universalApproximation (isSOS (LinearMap.range P.mulVecLin)) e →
        negativeMass l ≤ e := by
  let V := LinearMap.range P.mulVecLin
  obtain ⟨l,hl,hmax⟩ := (normalizedSOSDual_isCompact V).exists_isMaxOn
    (normalizedSOSDual_nonempty V) (f := negativeMass)
      (by unfold negativeMass; fun_prop)
  have hd0 : 0 ≤ negativeMass l := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hd1 : negativeMass l ≤ 1/2 := by
    have h := negativeMass_le_half_absoluteMass l (hl.1 _ (isSOS_one V hone))
    rwa [hl.2] at h
  have hnorm (a : ι → ℝ) (ha : ∀ p, isSOS V p → 0 ≤ pairing a p) :
      negativeMass a ≤ negativeMass l*absoluteMass a := by
    have hna : 0 ≤ absoluteMass a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    by_cases hz : absoluteMass a=0
    · have hzero : a=0 := by
        funext i
        have hi : |a i| ≤ absoluteMass a :=
          Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
        rw [hz] at hi
        simpa using abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
      simp [hzero,negativeMass,absoluteMass]
    · have hp : 0 < absoluteMass a := lt_of_le_of_ne hna (Ne.symm hz)
      have hn : ((absoluteMass a)⁻¹ • a) ∈ normalizedSOSDual V := by
        constructor
        · intro p hps
          rw [pairing_smul_left]
          exact mul_nonneg (inv_nonneg.mpr hna) (ha p hps)
        · rw [absoluteMass_smul_nonneg a _ (inv_nonneg.mpr hna),inv_mul_cancel₀ hz]
      have hm : negativeMass ((absoluteMass a)⁻¹ • a) ≤ negativeMass l := hmax hn
      rw [negativeMass_smul_nonneg a _ (inv_nonneg.mpr hna)] at hm
      have hm' := mul_le_mul_of_nonneg_left hm hp.le
      rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul] at hm'
      nlinarith
  have hfeas := (universalApproximation_dual_iff
    {a : ι → ℝ | ∀ p, isSOS V p → 0 ≤ pairing a p} (negativeMass l) hd0 hd1).mpr hnorm
  have heq : dualInequalities {a : ι → ℝ | ∀ p, isSOS V p → 0 ≤ pairing a p} = isSOS V := by
    funext p
    exact propext (isSOS_range_iff_dualInequalities P hPt hP p).symm
  rw [heq] at hfeas
  refine ⟨l,hl,hfeas,?_⟩
  intro e he
  let f : ι → Bool := fun i => decide (l i < 0)
  obtain ⟨p,hp,_,herr⟩ := he f
  apply negativeMass_le_error l p e hl.2 (hl.1 p hp)
  intro i
  simpa only [f,negativeIndicator,decide_eq_true_eq] using herr i

/-- The least error simultaneously feasible for every Boolean function. -/
noncomputable def commonSOSError (V : Submodule ℝ (ι → ℝ)) : ℝ :=
  sInf {e : ℝ | universalApproximation (isSOS V) e}

 theorem negativeMass_le_common_error (V : Submodule ℝ (ι → ℝ))
    (a : ι → ℝ) (ha : a ∈ normalizedSOSDual V) (e : ℝ)
    (he : universalApproximation (isSOS V) e) : negativeMass a ≤ e := by
  let f : ι → Bool := fun i => decide (a i < 0)
  obtain ⟨p,hp,_,herr⟩ := he f
  apply negativeMass_le_error a p e ha.2 (ha.1 p hp)
  intro i
  simpa only [f,negativeIndicator,decide_eq_true_eq] using herr i

/-- Attained normalized-dual formula for the actual common SOS error. -/
theorem commonSOSError_dual_formula [Nonempty ι] (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P)
    (hone : (fun _ => (1:ℝ)) ∈ LinearMap.range P.mulVecLin) :
    ∃ l ∈ normalizedSOSDual (LinearMap.range P.mulVecLin),
      commonSOSError (LinearMap.range P.mulVecLin)=negativeMass l ∧
      ∀ a ∈ normalizedSOSDual (LinearMap.range P.mulVecLin),
        negativeMass a ≤ negativeMass l := by
  obtain ⟨l,hl,hfeas,hmin⟩ := sos_minimax_witness P hPt hP hone
  refine ⟨l,hl,?_,?_⟩
  · exact (show IsLeast {e : ℝ | universalApproximation
        (isSOS (LinearMap.range P.mulVecLin)) e} (negativeMass l) from
        ⟨hfeas,fun e he => hmin e he⟩).csInf_eq
  · intro a ha
    exact negativeMass_le_common_error _ a ha _ hfeas

#print axioms normalizedSOSDual_isCompact
#print axioms sos_minimax_witness
#print axioms commonSOSError_dual_formula
end AiMath.Quantum
