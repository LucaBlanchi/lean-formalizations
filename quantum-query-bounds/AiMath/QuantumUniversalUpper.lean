module

public import AiMath.QuantumQueryBatchSequential
public import AiMath.QuantumQueryTheorem2Maximum

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

def universalFeasibleErrors (n q : ℕ) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m r : ℕ), 0 < m ∧ r ≤ q ∧
    ∃ ψ : Cube n → QueryWorkspace n m → ℂ, PhysicalBitCircuit n m r ψ ∧
      ∀ f : Cube n → Bool, ∃ G : BinaryInstrument (QueryWorkspace n m),
        ∀ x, (if f x then acceptance G.zero ψ x else acceptance G.one ψ x) ≤ e}

noncomputable def universalError (n q : ℕ) := sInf (universalFeasibleErrors n q)

/-- Factor the physical realization before selecting the effect. -/
theorem common_state (n q : ℕ) (u : RetainedFourier n q → ℝ) (hu : (∑ S,(u S)^2)=1) :
    ∃ (d : ℕ), 0 < d ∧ ∃ ψ : Cube n → QueryWorkspace n d → ℂ,
      PhysicalBitCircuit n d q ψ ∧
      ∀ E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ,
        E.PosSemidef → (1-E).PosSemidef →
        ∃ H : BinaryInstrument (QueryWorkspace n d),
          ∀ x, acceptance H.zero ψ x = canonicalParallelAcceptance q E u x := by
  let J := canonicalBatchEmbedding n q
  have hJ : Jᴴ*J=1 := canonicalBatchEmbedding_isometry n q
  let v0 := J *ᵥ (fun S : RetainedFourier n q => (u S : ℂ))
  have hv0 : (∑ j,Complex.normSq (v0 j))=1 := by
    rw [isometry_normSq_sum J hJ]
    simpa only [Complex.normSq_ofReal,pow_two] using hu
  have hn : Nonempty (BatchFrequencyIndex n q) := ⟨⟨∅,by simp [cutoff]⟩⟩
  have hm : 0<CanonicalBatchDimension n q := Fintype.card_pos_iff.mpr hn
  let m := CanonicalBatchDimension n q
  let v := v0
  have hv := hv0
  let Ω:=BatchWorkspace n q m
  let M:=Fintype.card Ω
  let e : Fin M≃Ω:=(Fintype.equivFin Ω).symm
  let w : Fin M→ℂ:=v ∘e
  have hw : (∑a,Complex.normSq (w a))=1 := by
    dsimp [w]
    rw [e.sum_comp (fun j : Ω=>Complex.normSq (v j))]
    exact hv
  let schedule : ℕ→Fin M→Option (Fin n):=fun r a=>
    subsetSchedule (batchFrequency (e a).2.2 (e a).1) r
  let anc :=scheduledAncilla schedule w q
  have hu (x : Cube n) : anc x=(batchPhaseOracle n q m x*ᵥv) ∘e := by
    funext a
    rw [Function.comp_apply,batchPhaseOracle_action]
    change (∏r∈Finset.range q,(optionPhase
      (subsetSchedule (batchFrequency (e a).2.2 (e a).1) r) x:ℂ))*v (e a)=_
    rw [←Complex.ofReal_prod,subsetSchedule_phase _ (batchFrequency_card_le _ _)]
  let ψ : Cube n→QueryWorkspace n M→ℂ:=fun x=>phaseLift (n:=n) (anc x)
  have hψ : PhysicalBitCircuit n M q ψ:=scheduledAncilla_physical schedule w hw q
  have hM : 0<M := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨(fun _=>false,(⟨0,hm⟩,fun _=>none))⟩
  refine ⟨M,hM,ψ,hψ,?_⟩
  intro E hE hEc
  let Ec := E.map Complex.ofReal
  have hEcP : Ec.PosSemidef := real_psd_complex E hE
  have hEcC : (1-Ec).PosSemidef := by
    have he : (1 : Matrix (RetainedFourier n q) (RetainedFourier n q) ℂ)-Ec =
        (1-E).map Complex.ofReal := by
      ext i j
      by_cases h : i=j <;> simp [Ec,h]
    rw [he]
    exact real_psd_complex (1-E) hEc
  let K := J*Ec*Jᴴ
  have hK := isometry_effect_binary J hJ Ec hEcP hEcC
  obtain ⟨G,hG1,hG0⟩ := binaryInstrument_of_povm K hK.1 hK.2
  let Gswap : BinaryInstrument (BatchWorkspace n q (CanonicalBatchDimension n q)) :=
    ⟨G.one,G.zero,by rw [add_comm,G.complete]⟩
  have hprob (x : Cube n) : batchOutputMass true Gswap.zero v0 x=canonicalParallelAcceptance q E u x := by
    let y : RetainedFourier n q → ℂ := fun S => (canonicalParallelState q u x S : ℂ)
    have hs : batchPhaseOracle n q (CanonicalBatchDimension n q) x *ᵥ v0=J *ᵥ y := by
      simpa only [v0,J,y,canonicalParallelState,Complex.ofReal_mul] using canonicalBatchEmbedding_state n q u x
    have hb := congrArg Complex.re (normSq_sum_gram G.one
      (batchPhaseOracle n q (CanonicalBatchDimension n q) x *ᵥ v0))
    simp only [Complex.ofReal_re] at hb
    rw [hG1,hs,isometry_effect_Born J hJ Ec] at hb
    change (∑ j,Complex.normSq ((G.one *ᵥ (batchPhaseOracle n q (CanonicalBatchDimension n q) x *ᵥ v0)) j))=_
    rw [hs]
    calc
      _ = (star y ⬝ᵥ (Ec *ᵥ y)).re := hb
      _ = _ := by
        have hr : realEffect Ec=E := by ext i j; rfl
        have hh := (realEffect_quadratic Ec (canonicalParallelState q u x)).symm
        rw [hr] at hh
        exact hh
  have hp (W : Matrix Ω Ω ℂ) (x : Cube n) :
      acceptance (ancillaMatrix (n:=n) (W.submatrix e e)) ψ x=
        batchOutputMass true W v x := by
    rw [ancillaLift_acceptance,hu]
    rw [reindex_measurement_mass W e]
    rfl
  exact ⟨(Gswap.reindex e).ancillaLift,fun x => (hp Gswap.zero x).trans (hprob x)⟩

theorem universal_upper (n q : ℕ) :
    (1-retainedFraction n q)/(2*retainedFraction n q) ∈ universalFeasibleErrors n q := by
  have hα := retainedFraction_pos n q
  let u : RetainedFourier n q → ℝ := fun _ => retainedUniformWeight n q
  have hu := retainedUniformWeight_unit n q
  obtain ⟨m,hm,ψ,hψ,h⟩ := common_state n q u hu
  refine ⟨div_nonneg (sub_nonneg.mpr (retainedFraction_le_one n q)) (by positivity),
    m,q,hm,le_rfl,ψ,hψ,?_⟩
  intro f
  let P := cutoffMatrix n q
  let F : Matrix (Cube n) (Cube n) ℝ := Matrix.diagonal (fun x => bitSign (f x))
  let A := P*F*P
  let E0 := interrogationEffect A 1
  let T := cutoffWalshEmbedding n q
  let Ec := T.transpose*E0*T
  have hPt : P.transpose=P := (cutoffKernel_isSymm n q).eq
  have hP : P*P=P := cutoffKernel_idempotent n q
  have hFt : F.transpose=F := by simp [F]
  have hF : F.transpose*F=1 := by
    rw [hFt]
    dsimp [F]
    rw [Matrix.diagonal_mul_diagonal]
    simp
  have hAt : A.transpose=A := by dsimp [A]; simp [hPt,hFt,Matrix.mul_assoc]
  have hA : A.IsHermitian := by simpa [Matrix.IsHermitian] using hAt
  have hcomp : 1-E0=interrogationEffect A (-1) := by
    have hh := interrogationEffect_sum A hA
    dsimp [E0]
    rw [← hh]
    abel
  have hE0 := interrogationEffect_posSemidef A hA 1
  have hE0c : (1-E0).PosSemidef := by
    rw [hcomp]
    exact interrogationEffect_posSemidef A hA (-1)
  have hc := cutoffWalsh_compressed_effect n q E0 hE0 hE0c
  obtain ⟨G,hG⟩ := h Ec hc.1 hc.2
  refine ⟨G,?_⟩
  intro x
  have ho : acceptance G.one ψ x = 1-canonicalParallelAcceptance q Ec u x := by
    rw [← hG x,← hψ.output_probabilities G x]
    ring
  rw [hG x,ho]
  have hstate : T *ᵥ canonicalParallelState q u x=projectionColumnState n q x :=
    cutoffWalshEmbedding_projection n q x
  have hplus := cutoffWalsh_Born n q E0 (canonicalParallelState q u x)
  rw [hstate] at hplus
  have hminus := cutoffWalsh_Born n q (1-E0) (canonicalParallelState q u x)
  rw [hstate] at hminus
  have hEcComp : 1-Ec=T.transpose*(1-E0)*T := by
    dsimp [Ec]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,cutoffWalshEmbedding_isometry]
  have hprobplus : canonicalParallelAcceptance q Ec u x=
      projectionColumnState n q x ⬝ᵥ (E0 *ᵥ projectionColumnState n q x) := hplus.symm
  have hprobminus : canonicalParallelAcceptance q (1-Ec) u x=
      projectionColumnState n q x ⬝ᵥ ((1-E0) *ᵥ projectionColumnState n q x) := by
    change canonicalParallelState q u x ⬝ᵥ ((1-Ec) *ᵥ canonicalParallelState q u x)=_
    rw [hEcComp]
    exact hminus.symm
  let s := bitSign (f x)
  have hs : s*s=1 := bitSign_sq _
  have hFx : F *ᵥ Pi.single x 1 = s • Pi.single x 1 := by
    ext y
    by_cases h : y=x
    · subst y; simp [F,s,Matrix.mulVec_diagonal]
    · simp [F,s,Matrix.mulVec_diagonal,h]
  have hdiag : P x x=retainedFraction n q := cutoffKernel_diagonal n q x
  have hαx : 0<P x x := hdiag ▸ retainedFraction_pos n q
  have hvec : projectionColumnState n q x=(Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1) := by
    rw [hdiag]
    ext y
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_single_one]
    change cutoffKernel n q y x/Real.sqrt (retainedFraction n q)=
      (Real.sqrt (retainedFraction n q))⁻¹*cutoffKernel n q y x
    ring
  have hb := normalized_interrogation_error_le P F x s hPt hP hFt hF hs hFx hαx
  change dotProduct ((Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1))
    (interrogationEffect A (-s) *ᵥ ((Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1)))≤_ at hb
  rw [← hvec,hdiag] at hb
  cases hf : f x with
  | true => simpa [hf,s,bitSign,hprobplus,E0] using hb
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [← canonicalParallelAcceptance_complement q Ec u hu x,hprobminus,hcomp]
    simpa [hf,s,bitSign] using hb

#print axioms universal_upper
end AiMath.Quantum
