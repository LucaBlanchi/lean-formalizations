module

public import AiMath.QuantumHammingPreparedWalk
public import AiMath.QuantumHammingWordReadout
public import AiMath.QuantumHammingCoinPacketDistance
public import AiMath.QuantumHammingPhysicalSampling
public import AiMath.QuantumRecoveryMatchingBind

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem matchingRealWalk_iterate_norm_sub (n:ℕ) (x:Cube n) (T:ℕ)
    (a b:EuclideanSpace ℂ (MatchingWalkPort n)) :
    ‖(matchingRealWalk n x)^[T] a-(matchingRealWalk n x)^[T] b‖=‖a-b‖ := by
  induction T with
  | zero=>rfl
  | succ T ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      ←matchingRealWalkOperator_apply n x ((matchingRealWalk n x)^[T] a),
      ←matchingRealWalkOperator_apply n x ((matchingRealWalk n x)^[T] b),
      ←map_sub,(matchingRealWalkOperator n x).norm_map,ih]

/-- Local analysis of a specified packet, not an algorithm-existence
assumption. Only `walk` is the analytic transport norm defect. -/
structure PacketAnalyticControl (n L T:ℕ) (η bhat h epsCoin epsWalk:ℝ)
    (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ) where
  promise : Cube n → Prop
  target : (x:Cube n) → EuclideanSpace ℂ (RadialIndex n x)
  sites : ∀x,promise x → L≤min (colorSet x false).card (colorSet x true).card
  close : ∀x,promise x → ∀k:Fin L,|radialBeta n k.val x-βhat k|≤η
  coin : ∀x,promise x → ∀j,coeff j≠0 →
    |chiUp n bhat j.val-chiUp n (radialBias x) j.val|+
      |chiDown n bhat j.val-chiDown n (radialBias x) j.val|≤epsCoin
  walk : ∀x,promise x →
    ‖(matchingRealWalk n x)^[T] (estimatedChiPacket n (radialBias x) coeff x)-
      matchingRadialEmbedding n x (target x)‖≤epsWalk
  good : ∀x,promise x → ∀r:RadialIndex n x,(target x).ofLp r≠0 → ∀M:Matching n,
    Colorful x M → M.val.card=r.1.val → matchingCleanupGood x M h

 theorem prepared_packet_total_distance (n L m T:ℕ) (hn:0<n) (c η bhat h epsCoin epsWalk:ℝ)
    (coeff:Fin (n+1) → ℝ) (hmass:(∑t,(coeff t)^2)=1)
    (hsupp:∀t,L<t.val → coeff t=0) (βhat:Fin L → ℝ)
    (hCoin:0≤epsCoin) (hWalk:0≤epsWalk)
    (ctl:PacketAnalyticControl n L T η bhat h epsCoin epsWalk coeff βhat)
    (Q:BitUnitaryWord n (FullPreparationPort n L)) (x:Cube n) (hx:ctl.promise x)
    (hprep:‖Q.run x (initialPreparationPacket n L hn coeff)-
      packetHistoryEmbedding n L hn ((matchingRealWalk n x)^[T] (estimatedChiPacket n bhat coeff x))‖^2≤
      2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2))) :
    ‖Q.run x (initialPreparationPacket n L hn coeff)-
      packetHistoryEmbedding n L hn (matchingRadialEmbedding n x (ctl.target x))‖^2≤
      (Real.sqrt (2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2)))+epsCoin+epsWalk)^2 := by
  let E:=packetHistoryEmbedding n L hn
  let a:=Q.run x (initialPreparationPacket n L hn coeff)
  let u:=estimatedChiPacket n bhat coeff x
  let v:=estimatedChiPacket n (radialBias x) coeff x
  let w:=matchingRadialEmbedding n x (ctl.target x)
  let W:=matchingRealWalk n x
  let Ep:ℝ:=2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2))
  have hEp:0≤Ep:=by dsimp [Ep];positivity
  have hPrep:‖a-E (W^[T] u)‖≤Real.sqrt Ep := by
    have hs:=Real.sq_sqrt hEp
    have hp:=Real.sqrt_nonneg Ep
    change ‖a-E (W^[T] u)‖^2≤Ep at hprep
    nlinarith [norm_nonneg (a-E (W^[T] u))]
  have hsite (j:Fin (n+1)) (hj:coeff j≠0) :
      j.val≤min (colorSet x false).card (colorSet x true).card := by
    have he:j.val≤L :=by by_contra hh;exact hj (hsupp j (by omega))
    exact he.trans (ctl.sites x hx)
  have hCoinSq:=estimatedChiPacket_distance_sq_le x coeff bhat epsCoin hCoin hmass hsite (ctl.coin x hx)
  have hCoinNorm:‖u-v‖≤epsCoin :=by nlinarith [norm_nonneg (u-v)]
  have hCoinRaw:‖E (W^[T] u)-E (W^[T] v)‖≤epsCoin := by
    rw [←map_sub,E.norm_map]
    exact (matchingRealWalk_iterate_norm_sub n x T u v).le.trans hCoinNorm
  have hWalkRaw:‖E (W^[T] v)-E w‖≤epsWalk := by
    rw [←map_sub,E.norm_map]
    exact ctl.walk x hx
  have htotal:‖a-E w‖≤Real.sqrt Ep+epsCoin+epsWalk := by
    have h1 : ‖a-E w‖≤‖a-E (W^[T] u)‖+‖E (W^[T] u)-E w‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (a-E (W^[T] u)) (E (W^[T] u)-E w)
    have h2 : ‖E (W^[T] u)-E w‖≤‖E (W^[T] u)-E (W^[T] v)‖+‖E (W^[T] v)-E w‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (E (W^[T] u)-E (W^[T] v)) (E (W^[T] v)-E w)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htotal

/-- Actual prepared word, finite readout and capped matching cleanup.
The local transport defect is an analytic input; no final counting
algorithm is assumed. -/
theorem prepared_walk_matching_count (n L m T J:ℕ) (hn:0<n)
    (c η bhat h epsCoin epsWalk:ℝ) (hh:0≤h) (hCoin:0≤epsCoin) (hWalk:0≤epsWalk)
    (coeff:Fin (n+1) → ℝ) (hmass:(∑t,(coeff t)^2)=1)
    (hsupp:∀t,L<t.val → coeff t=0) (βhat:Fin L → ℝ)
    (ctl:PacketAnalyticControl n L T η bhat h epsCoin epsWalk coeff βhat)
    (hCap:FixedPreparedWalkCap n L m T hn c η bhat coeff βhat) :
    ∃(W:Type) (_:Fintype W)
      (B:ReadoutAlgorithm n 2 W ℕ (L*(2*m+1)+T+Nat.ceil (recoveryCost J*(h+1)))),
      ∀x,ctl.promise x → readoutMass B x (fun y=>y≠(colorSet x true).card)≤
        (Real.sqrt (2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2)))+epsCoin+epsWalk)^2+(1/8:ℝ)^J := by
  obtain ⟨Q,hQ,hQb⟩:=hCap
  let A:=packetWordReadout n L hn coeff hmass Q
  let err:ℝ:=(Real.sqrt (2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2)))+epsCoin+epsWalk)^2
  have hfirst:∀x,ctl.promise x → readoutMass A x
      (fun p=>¬matchingCleanupGood x (packetReadoutMatching n L p) h)≤err := by
    intro x hx
    have hmassBad:=packet_readout_bad_mass_le_distance n L hn coeff hmass Q x (ctl.target x)
      (fun M=>matchingCleanupGood x M h) (ctl.good x hx)
    exact hmassBad.trans (prepared_packet_total_distance n L m T hn c η bhat h epsCoin epsWalk
      coeff hmass hsupp βhat hCoin hWalk ctl Q x hx (hQb x (ctl.sites x hx) (ctl.close x hx)))
  have he:=matching_cleanup_after_readout (⟨0,hn⟩:Fin n) A (packetReadoutMatching n L) J h hh
    ctl.promise (fun x p=>matchingCleanupGood x (packetReadoutMatching n L p) h) err
    (fun _ _ hp=>hp) hfirst
  rw [hQ] at he
  exact he

#print axioms prepared_walk_matching_count
end AiMath.Quantum.Hamming
