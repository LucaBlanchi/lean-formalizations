module

public import AiMath.QuantumHammingConcreteWalkChild
public import AiMath.QuantumRecoveryCoarseBind
public import AiMath.QuantumRecoverySkipReadout
public import AiMath.QuantumHammingResourceBudget
public import AiMath.QuantumHammingCountingToBent
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open AiMath.Quantum Filter Topology
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Complement mass follows from the actual final-state norm. -/
theorem readoutMass_not_le_of_good {n d T : ℕ} [NeZero d]
    {W X : Type} [Fintype W] (A : ReadoutAlgorithm n d W X T)
    (x : Cube n) (P : X→Prop) (δ : ℝ)
    (h : 1-δ≤readoutMass A x P) : readoutMass A x (fun y=>¬P y)≤δ := by
  have hsum : readoutMass A x P+readoutMass A x (fun y=>¬P y)=1 := by
    unfold readoutMass
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑p,Complex.normSq ((A.finalState x).ofLp p) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : P (A.readout p) <;>simp [hp]
      _ = 1 := by
        simp only [Complex.normSq_eq_norm_sq]
        rw [←EuclideanSpace.norm_sq_eq,A.norm_finalState]
        norm_num
  linarith

theorem real_trueColorCard {n : ℕ} (x : Cube n) :
    (∑i:Fin n,if x i then (1:ℝ) else 0)=((colorSet x true).card:ℝ) := by
  simp only [colorSet,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- Fixed recovery repetitions and skip margin, before the dimension. -/
theorem exists_recovery_parameters {δ : ℝ} (hδ : 0<δ) :
    ∃J:ℕ,∃alpha:ℝ,0<alpha ∧ alpha≤1 ∧
      (1/8:ℝ)^J≤δ ∧ recoveryCost J*Real.sqrt alpha≤1/4 := by
  have hpow : Tendsto (fun J:ℕ=>(1/8:ℝ)^J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J,hJ⟩:=Filter.Eventually.exists ((tendsto_order.1 hpow).2 δ hδ)
  let C:=recoveryCost J
  have hC : 0<C := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (recoveryCost_ge_three J)
  let a:ℝ:=1/(4*C)
  have hap : 0<a := by dsimp [a];positivity
  have ha1 : a≤1 := by
    apply (div_le_iff₀ (by positivity : 0<4*C)).2
    have hc:=recoveryCost_ge_three J
    change 3≤C at hc
    nlinarith
  refine ⟨J,a^2,sq_pos_of_pos hap,by nlinarith,hJ.le,?_⟩
  rw [Real.sqrt_sq hap.le]
  change C*(1/(4*C))≤1/4
  have he : C*(1/(4*C))=(1/4:ℝ) := by field_simp [hC.ne']
  exact he.le

/-- Coarse estimation followed by known skip/walk children, padded to a
common cap. This finite composition is later instantiated with the actual
packet program and the proved global transport theorem. -/
theorem coarse_concrete_children_count (n : ℕ) (hn : 0<n)
    (alpha L δ ε : ℝ) (m J : ℕ) (ha : 0<alpha) (ha1 : alpha≤1)
    (hL : 0≤L) (hδ : 0<δ) (hδ1 : δ<1) (hε : 0≤ε)
    (hs : 1≤cubeScale n) (hlarge : 8/alpha≤cubeScale n)
    (hskip : recoveryCost J*Real.sqrt alpha≤1/4) (hJ : (1/8:ℝ)^J≤ε)
    (hwalk : ∀bhat:ℝ,coarseBiasBound n bhat<(1-alpha)*(n:ℝ) →
      ∃ (W : Type) (_ : Fintype W)
        (B : ReadoutAlgorithm n 2 W ℕ
          (Nat.ceil (2*packetWidth L (cubeScale n) (coarseBiasBound n bhat))*(2*m+1)+
            evenWalkTime n (coarseBiasBound n bhat) (packetWidth L (cubeScale n) (coarseBiasBound n bhat))+
            Nat.ceil (recoveryCost J*(cleanupParameter alpha
              (packetWidth L (cubeScale n) (coarseBiasBound n bhat))
              (coarseBiasBound n bhat) (cubeScale n)+1)))),
        ∀x,coarseBiasPromise n bhat x → readoutMass B x (fun y=>y≠(colorSet x true).card)≤ε)
    (hclear : ∀bhat:ℝ,coarseBiasBound n bhat<(1-alpha)*(n:ℝ) →
      coarseBiasBound n bhat≤(n:ℝ)-6*packetWidth L (cubeScale n) (coarseBiasBound n bhat)) :
    ∃ (W : Type) (_ : Fintype W) (T : ℕ) (B : ReadoutAlgorithm n 2 W ℕ T),
      (T:ℝ)≤(n:ℝ)/2+
        (walkChildCoefficient alpha L m J+64*((Nat.ceil (9*Real.log (1/δ))+1:ℕ):ℝ))*cubeScale n+
        (walkChildConstant m J+64*((Nat.ceil (9*Real.log (1/δ))+1:ℕ):ℝ)+1) ∧
      ∀x,readoutMass B x (fun y=>y≠(colorSet x true).card)≤δ+ε := by
  letI : NeZero n:=⟨by omega⟩
  let anchor : Fin n:=⟨0,hn⟩
  have hspos:=cubeScale_pos hn
  have hscale : (n:ℝ)=(cubeScale n)^3 :=(cubeScale_cubed n).symm
  obtain ⟨X,W₀,hX,hDec,hW₀,T₀,A₀,bias,hT₀,hbias,hcoarse⟩:=
    coarse_bias_scale_readout anchor (cubeScale n) hs hscale hδ hδ1
  letI : Fintype X:=hX
  letI : DecidableEq X:=hDec
  letI : Fintype W₀:=hW₀
  let Good : Cube n→X→Prop:=fun x z=>coarseBiasPromise n (bias z) x
  let Tchild:=Nat.ceil ((n:ℝ)/2+walkChildCoefficient alpha L m J*cubeScale n+walkChildConstant m J)
  have hbad : ∀x,readoutMass A₀ x (fun z=>¬Good x z)≤δ := by
    intro x
    apply readoutMass_not_le_of_good A₀ x (Good x) δ
    have hc:=hcoarse x
    simp only [real_trueColorCard,←radialBias_eq_dimension_sub_twice] at hc
    exact hc
  have hchildren : ∀z:X,∃ (W : Type) (_ : Fintype W) (T : ℕ)
      (B : ReadoutAlgorithm n 2 W ℕ T),T≤Tchild ∧
      ∀x,Good x z→ readoutMass B x (fun y=>y≠(colorSet x true).card)≤ε := by
    intro z
    by_cases hz : (1-alpha)*(n:ℝ)≤coarseBiasBound n (bias z)
    · obtain ⟨W,hW,T,B,hT,hB⟩:=coarse_skip_readout_fixed anchor J (cubeScale n) alpha
        (bias z) hspos.le ha hscale hlarge hskip
      refine ⟨W,hW,T,B,?_,?_⟩
      · have hb:=skip_within_walk_child_budget m J (Nat.cast_nonneg n) hspos.le ha hL hT
        exact_mod_cast hb.trans (Nat.le_ceil ((n:ℝ)/2+walkChildCoefficient alpha L m J*cubeScale n+walkChildConstant m J))
      · intro x hx
        exact (hB x hx hz).trans hJ
    · have hz' : coarseBiasBound n (bias z)<(1-alpha)*(n:ℝ):=lt_of_not_ge hz
      obtain ⟨W,hW,B,hB⟩:=hwalk (bias z) hz'
      refine ⟨W,hW,_,B,?_,hB⟩
      have hb:=packet_walk_child_resource_bound m J hspos hscale ha hL
        (by unfold coarseBiasBound;positivity) (hclear (bias z) hz')
      exact_mod_cast hb.trans (Nat.le_ceil ((n:ℝ)/2+walkChildCoefficient alpha L m J*cubeScale n+walkChildConstant m J))
  obtain ⟨W,hW,B,hB⟩:=coarse_cleanup_bind A₀ Good (fun x=>(colorSet x true).card)
    δ ε hε hbad hchildren
  refine ⟨W,hW,T₀+Tchild,B,?_,hB⟩
  push_cast
  exact common_child_coarse_budget m J (Nat.cast_nonneg n) hspos.le ha hL
    (by simpa only [Nat.cast_add,Nat.cast_one] using hT₀)

#print axioms coarse_concrete_children_count
end
end AiMath.Quantum.Hamming
