module

public import AiMath.QuantumHammingWalkCleanup

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

abbrev ConditionalWeightReadout (n q:ℕ) (err:ℝ) (promise:Cube n → Prop) : Prop :=
  ∃(W:Type) (_:Fintype W) (B:ReadoutAlgorithm n 2 W ℕ q),
    ∀x,promise x → readoutMass B x (fun y=>y≠(colorSet x true).card)≤err

/-- Operational upper-bound interface with one size-independent amplification
count. Its only remaining analytic transport premise is `ctl.walk`; no
counting algorithm or quantum error bound is supplied as a hypothesis. -/
theorem uniform_prepared_walk_matching_count (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∃m:ℕ,∀n L:ℕ,∀hn:0<n,∀η:ℝ,0≤η → η≤c/4 →
      ∀coeff:Fin (n+1) → ℝ,(∑t,(coeff t)^2)=1 → (∀t,L<t.val → coeff t=0) →
      ∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → ∀bhat:ℝ,
      (∀t,coeff t≠0 → 0<(n:ℝ)-2*t.val ∧|bhat|<(n:ℝ)-2*t.val) →
      ∀T J:ℕ,∀h:ℝ,0≤h → ∀epsCoin epsWalk:ℝ,0≤epsCoin → 0≤epsWalk →
      ∀ctl:PacketAnalyticControl n L T η bhat h epsCoin epsWalk coeff βhat,
      ConditionalWeightReadout n (L*(2*m+1)+T+Nat.ceil (recoveryCost J*(h+1)))
        ((Real.sqrt (2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2)))+epsCoin+epsWalk)^2+(1/8:ℝ)^J)
        ctl.promise := by
  obtain ⟨m,hm⟩:=uniform_prepared_walk c hc hc1
  refine ⟨m,fun n L hn η hη hηC coeff hmass hsupp βhat hhat bhat hdom T J h hh epsCoin epsWalk hCoin hWalk ctl=>?_⟩
  exact prepared_walk_matching_count n L m T J hn c η bhat h epsCoin epsWalk hh hCoin hWalk
    coeff hmass hsupp βhat ctl
    (hm n L hn η hη hηC coeff hmass hsupp βhat hhat bhat hdom T)

#print axioms uniform_prepared_walk_matching_count
end AiMath.Quantum.Hamming
