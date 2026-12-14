module

public import AiMath.QuantumHammingAdaptiveComposition
public import AiMath.QuantumHammingPreparationLimits
public import AiMath.QuantumHammingUniformParameters
public import AiMath.QuantumHammingConcreteTransportLimit

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open AiMath.Quantum Filter Topology
attribute [local instance] Classical.propDecidable
noncomputable section

 theorem concreteChildError_le_of_small {n R J : ℕ} (hn : 0<n)
    {alpha δ : ℝ} (ha : 0<alpha) (hδ : 0<δ)
    (hprep : 1024*(R:ℝ)*Real.pi^2/(alpha^4*(cubeScale n)^2)≤δ^2)
    (hcoin : concreteCoinError n alpha≤δ) (hJ : (1/8:ℝ)^J≤δ) :
    concreteChildError n R J alpha δ≤9*δ^2+δ := by
  have hs:=cubeScale_pos hn
  have he : 2*((R:ℝ)*(Real.pi^2/(2*(alpha/2)^2)*(16/(alpha*cubeScale n))^2))=
      1024*(R:ℝ)*Real.pi^2/(alpha^4*(cubeScale n)^2) := by
    field_simp [ha.ne',hs.ne'] <;>ring
  have hroot : Real.sqrt (2*((R:ℝ)*(Real.pi^2/(2*(alpha/2)^2)*(16/(alpha*cubeScale n))^2)))≤δ := by
    rw [he]
    exact (Real.sqrt_le_iff).2 ⟨hδ.le,hprep⟩
  unfold concreteChildError
  have hcoin0 : 0≤concreteCoinError n alpha := by unfold concreteCoinError;positivity
  have hroot0:=Real.sqrt_nonneg (2*((R:ℝ)*(Real.pi^2/(2*(alpha/2)^2)*(16/(alpha*cubeScale n))^2)))
  nlinarith

/-- The adaptive Hamming-weight algorithm: coarse estimation, a known
skip/walk branch, and capped cleanup. All children are actual finite query
programs, and the transport input is discharged by the global theorem. -/
theorem hamming_count_fixed_error_cubeRoot :
    ∀ε:ℝ,0<ε→ε<1/2→∃C B:ℝ,0≤C ∧ 0≤B ∧
      ∀ᶠ n:ℕ in atTop,∃ (W : Type) (_ : Fintype W) (T : ℕ)
        (A : ReadoutAlgorithm n 2 W ℕ T),
        T≤Nat.ceil ((n:ℝ)/2+C*cubeScale n+B) ∧
        ∀x,readoutMass A x (fun y=>y≠(colorSet x true).card)≤ε := by
  intro ε hε hεhalf
  let δ:=ε/10
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδ1 : δ<1 := by dsimp [δ];linarith
  obtain ⟨J,alpha,ha,ha1,hJ,hskip⟩:=exists_recovery_parameters hδ
  obtain ⟨L,hL,hTransport⟩:=eventual_concreteTransportDefect alpha ha ha1 δ hδ
  obtain ⟨m,hm⟩:=uniform_packetWidth_walk_child alpha ha ha1
  let K:ℝ:=64*((Nat.ceil (9*Real.log (1/δ))+1:ℕ):ℝ)
  let C:=walkChildCoefficient alpha L m J+K
  let B:=walkChildConstant m J+K+1
  have hL0 : 0≤L := by linarith
  have hK : 0≤K :=by dsimp [K];positivity
  have hC : 0≤C :=add_nonneg (walkChildCoefficient_nonneg ha hL0 m J) hK
  have hB : 0≤B :=by dsimp [B];linarith [walkChildConstant_nonneg m J]
  refine ⟨C,B,hC,hB,?_⟩
  filter_upwards [hTransport,eventual_uniform_packet_parameters ha ha1 hL,
      eventual_uniform_preparation_errors ha hL0 hδ,eventually_ge_atTop (1:ℕ),
      (tendsto_atTop.1 tendsto_cubeScale) (max 1 (8/alpha))]
    with n hTransport hParams hErrors hn1 hScaleKnown
  have hn : 0<n :=by omega
  have hnR : 0<(n:ℝ) :=by exact_mod_cast hn
  have hs:=cubeScale_pos hn
  let εchild:ℝ:=9*δ^2+δ
  have hchild0 : 0≤εchild :=by dsimp [εchild];positivity
  have hchildJ : (1/8:ℝ)^J≤εchild :=by dsimp [εchild];nlinarith
  have hslarge : 8/alpha≤cubeScale n :=(le_max_right 1 (8/alpha)).trans hScaleKnown
  have hs1 : 1≤cubeScale n :=(le_max_left 1 (8/alpha)).trans hScaleKnown
  have hWalkChildren : ∀bhat:ℝ,coarseBiasBound n bhat<(1-alpha)*(n:ℝ) →
      ∃ (W : Type) (_ : Fintype W)
        (A : ReadoutAlgorithm n 2 W ℕ
          (Nat.ceil (2*packetWidth L (cubeScale n) (coarseBiasBound n bhat))*(2*m+1)+
            evenWalkTime n (coarseBiasBound n bhat) (packetWidth L (cubeScale n) (coarseBiasBound n bhat))+
            Nat.ceil (recoveryCost J*(cleanupParameter alpha
              (packetWidth L (cubeScale n) (coarseBiasBound n bhat))
              (coarseBiasBound n bhat) (cubeScale n)+1)))),
        ∀x,coarseBiasPromise n bhat x → readoutMass A x (fun y=>y≠(colorSet x true).card)≤εchild := by
    intro bhat hb
    have hD0 : 4*(cubeScale n)^2≤coarseBiasBound n bhat :=by unfold coarseBiasBound;linarith [abs_nonneg bhat]
    obtain ⟨hscale,hsmall,hell,hDim,hR,hEta⟩:=hParams (coarseBiasBound n bhat) hD0 hb.le
    obtain ⟨W,hW,A,hA⟩:=hm n hn L bhat hell hsmall hb.le hDim hEta J δ hδ.le (hTransport bhat hb.le)
    letI : Fintype W:=hW
    have hDdim : coarseBiasBound n bhat≤(n:ℝ) :=by nlinarith
    have herrs:=hErrors (coarseBiasBound n bhat) hDdim
    have hErr:=concreteChildError_le_of_small hn ha hδ herrs.1 herrs.2 hJ
    exact ⟨W,hW,A,fun x hx=>(hA x hx).trans hErr⟩
  have hclear : ∀bhat:ℝ,coarseBiasBound n bhat<(1-alpha)*(n:ℝ) →
      coarseBiasBound n bhat≤(n:ℝ)-6*packetWidth L (cubeScale n) (coarseBiasBound n bhat) := by
    intro bhat hb
    have hD0 : 4*(cubeScale n)^2≤coarseBiasBound n bhat :=by unfold coarseBiasBound;linarith [abs_nonneg bhat]
    have hp:=hParams (coarseBiasBound n bhat) hD0 hb.le
    nlinarith [hp.2.1]
  obtain ⟨W,hW,T,A,hT,hA⟩:=coarse_concrete_children_count n hn alpha L δ εchild m J
    ha ha1 hL0 hδ hδ1 hchild0 hs1 hslarge hskip hchildJ hWalkChildren hclear
  letI : Fintype W:=hW
  refine ⟨W,hW,T,A,?_,?_⟩
  · exact_mod_cast hT.trans (Nat.le_ceil ((n:ℝ)/2+C*cubeScale n+B))
  · intro x
    have hh:=hA x
    dsimp [εchild,δ] at hh
    nlinarith

/-- No external Hamming-weight premise remains in this fixed-error
upper bound for the manuscript's explicit symmetric bent function. -/
theorem symmetricBent_fixed_error_cubeRoot :
    FixedErrorCubeRootUpperBound symmetricBentFunction :=
  symmetricBent_fixed_upper_of_counting hamming_count_fixed_error_cubeRoot

#print axioms hamming_count_fixed_error_cubeRoot
#print axioms symmetricBent_fixed_error_cubeRoot
end
end AiMath.Quantum.Hamming
