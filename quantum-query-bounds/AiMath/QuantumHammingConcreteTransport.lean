module

public import AiMath.QuantumHammingGlobalTransport
public import AiMath.QuantumHammingConcreteWalkChild
public import AiMath.QuantumHammingDiscreteInitialBounds
public import AiMath.QuantumHammingUniformParameters
public import AiMath.QuantumHammingErrorScaling

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open Filter Topology
open scoped ContDiff BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

private theorem field_packet_eq (n : ℕ) (x : Cube n) (f : ℝ → ℝ) :
    sampledPhysicalField n x (vectorPacket n (radialBias x) f)=sampledPhysicalPacket n x f := by
  simp only [sampledPhysicalField,sampledPhysicalPacket,sampledRadialPacket_eq_field]

/-- The actual bump, coordinate transfer and stopping schedule satisfy the
complete transport estimate. The constant C is uniform before all parameters. -/
theorem concrete_transport_uniform_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (alpha L : ℝ), 0<alpha → alpha≤1 → 4≤L →
      ∀ (n : ℕ), 0<n → ∀ (bhat : ℝ),
      let s := cubeScale n
      let D := coarseBiasBound n bhat
      let ell := packetWidth L s D
      L≤s → 8≤ell → 6*ell≤alpha*(n:ℝ)/2 → 2*ell<(n:ℝ)+1 →
      D≤(1-alpha)*(n:ℝ) →
      concreteTransportDefect n ell bhat
        ((288*localSpatialErrorConstant C (8/alpha+1)+localTimeErrorConstant C (8/alpha+1))/L^2+
          16*localSpatialErrorConstant C (8/alpha+1)*(Real.log (n:ℝ)+4)/(L*s)) := by
  obtain ⟨C,hC,hjets⟩ := discreteInitialProfile_uniform_jets
  refine ⟨C,hC,?_⟩
  intro alpha L halpha halpha1 hL n hn bhat s D ell hsL hell hsmall hDim hDn
  intro x hx
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<s := cubeScale_pos hn
  have hs3 : (n:ℝ)=s^3 := (cubeScale_cubed n).symm
  have hL1 : 1≤L := by linarith only [hL]
  have hLp : 0<L := by linarith only [hL]
  have hellpos : 0<ell := by linarith only [hell]
  have hDlow : 4*s^2≤D := by
    dsimp [D,coarseBiasBound,s]
    linarith [abs_nonneg bhat]
  have hDpos : 0<D := by nlinarith only [hDlow,sq_pos_of_pos hs]
  have hbD : |radialBias x|≤D := (coarseBiasPromise_bounds hx).1
  have hwall : 3*ell≤((n:ℝ)-|radialBias x|)/2 := by
    nlinarith only [hsmall,hDn,hbD,mul_le_mul_of_nonneg_right halpha1 hnR.le,mul_pos halpha hnR]
  have hgap : 2*ell<((n:ℝ)-|radialBias x|)/2 := by linarith only [hwall,hellpos]
  let d := |radialBias x|
  change 3*ell≤((n:ℝ)-d)/2 at hwall
  let p := initialRemaining (n:ℝ) d (2*ell)
  let q := initialRemaining (n:ℝ) d ell
  let J := ⌊walkSchedule n D ell/2⌋₊
  let F := initialProfile n (radialBias x) (discretePacketProfile (n+1) ell)
  have hd : 0≤d := abs_nonneg _
  have htime : 2*J=evenWalkTime n D ell := rfl
  have hstop : ell≤p-((2*J:ℕ):ℝ) := by
    rw [htime]
    exact (stopping_endpoint_bounds hnR halpha halpha1 hd hbD hDn hellpos.le hsmall).1
  have hpq : p≤q := by
    exact remainingTime_mono hd (by change 0≤((n:ℝ)-d)/2-2*ell; linarith only [hwall,hellpos])
      (by change ((n:ℝ)-d)/2-2*ell≤((n:ℝ)-d)/2-ell; linarith only [hellpos])
  have hpnon : 0≤p := remainingTime_nonneg _ _
  have hpn : p≤(n:ℝ) := by
    have hsq := initialRemaining_sq hd (show 2*ell≤((n:ℝ)-d)/2 by linarith only [hwall,hellpos])
    change 4*p^2=((n:ℝ)-2*(2*ell))^2-d^2 at hsq
    have hsite : 4*ell≤(n:ℝ) := by linarith only [hwall,hd,hellpos]
    have hpoly : ((n:ℝ)-4*ell)^2≤(n:ℝ)^2 := by nlinarith only [hsite,hellpos]
    nlinarith only [hsq,hpoly,hpnon,hnR,sq_nonneg d]
  have hJn : J≤n := by
    have hJ0 : (0:ℝ)≤(J:ℝ) := Nat.cast_nonneg _
    have hst := hstop
    push_cast at hst
    have hJ : (J:ℝ)≤(n:ℝ) := by linarith only [hst,hpn,hJ0,hellpos]
    exact_mod_cast hJ
  have hwidth : q-p+2≤(8/alpha+1)*ell := by
    have hmono : initialRemaining (n:ℝ) d (3*ell)≤p := by
      exact remainingTime_mono hd (by change 0≤((n:ℝ)-d)/2-3*ell; linarith only [hwall,hellpos])
        (by change ((n:ℝ)-d)/2-3*ell≤((n:ℝ)-d)/2-2*ell; linarith only [hellpos])
    have hw := initial_band_width hnR halpha halpha1 hd hbD hDn hellpos.le hsmall
    change q-initialRemaining (n:ℝ) d (3*ell)≤8*ell/alpha at hw
    have he : (8/alpha+1)*ell=8*ell/alpha+ell := by ring
    rw [he]
    linarith only [hw,hmono,hell]
  have hband : ∀z,F z≠0 → p≤z ∧ z≤q := by
    intro z hz
    exact initialProfile_band hgap (fun _ hz=>discretePacketProfile_band hellpos hz) hz
  have hFsmooth : ContDiff ℝ ∞ F := discreteInitialProfile_smooth hellpos hgap
  have hFjets := hjets (n+1) (n:ℝ) (radialBias x) ell hell
    (by simpa only [Nat.cast_add,Nat.cast_one] using hDim) hwall
  have hellD : ell≤D := packetWidth_le_bias_upper hL1 hsL hDlow
  have hellsq : L^2*D≤ell^2 := packetWidth_squared_bias hLp.le hs.le hDpos.le
  have hbias : d≤ell^2 := bias_le_packetWidth_sq hL1 hs.le hd hbD
  have hclear : 8≤ inverseRemainingTime d ell := by
    have hc := packetWidth_clearance hL1 hsL hDlow hd hbD
    change L^2/2≤ inverseRemainingTime d ell at hc
    nlinarith only [hc,hL]
  have hqinv : inverseRemainingTime d q=((n:ℝ)-d)/2-ell :=
    inverseRemainingTime_remaining hd (by linarith only [hwall,hellpos])
  have hpinv : inverseRemainingTime d p=((n:ℝ)-d)/2-2*ell :=
    inverseRemainingTime_remaining hd (by linarith only [hwall,hellpos])
  have hleft : 1<((n:ℝ)-d)/2-inverseRemainingTime d q := by
    rw [hqinv]
    linarith only [hell]
  have haend : ell/2≤p-2-((2*J:ℕ):ℝ) := by linarith only [hstop,hell]
  have haendp : 0<p-2-((2*J:ℕ):ℝ) := by linarith only [haend,hell]
  have heffpos : 0<ell/2 := by positivity
  have hmonoend := inverseRemainingTime_mono (d:=d) heffpos.le haend
  have heffD : ell/2≤D := by linarith only [hellD,hellpos]
  have heffscale : (L/2)^2*D≤(ell/2)^2 := by nlinarith only [hellsq]
  have hmarginEff := inverseRemainingTime_scale_margin hd hbD hDpos heffpos heffD heffscale
  have haone : 1≤ inverseRemainingTime d (p-2-((2*J:ℕ):ℝ)) := by
    nlinarith only [hmarginEff,hmonoend,hL]
  have hmargin : (ell/2)^2/(d+ell/2)≤ inverseRemainingTime d (p-2-((2*J:ℕ):ℝ)) :=
    (inverseRemainingTime_lower hd heffpos).trans hmonoend
  have hp2 : 0≤p-2 := by
    have hJ0 : (0:ℝ)≤((2*J:ℕ):ℝ) := Nat.cast_nonneg _
    linarith only [hstop,hell,hJ0]
  have hbn : inverseRemainingTime d (p-2)≤(n:ℝ) := by
    have hm := inverseRemainingTime_mono (d:=d) hp2 (show p-2≤p by linarith)
    rw [hpinv] at hm
    linarith only [hm,hnR,hd,hellpos]
  have hg := matchingRealWalk_transport_error x (J:=J) (p:=p) (q:=q) (ell:=ell)
    (C:=C) (K:=8/alpha+1) hell hstop hJn hpq (by positivity) hwidth hbias hclear hleft
    haone hbn hmargin hC hband hFsmooth hFjets
  dsimp only at hg
  rw [zeroExtended_initialProfile_eq hellpos hwall] at hg
  simp only [field_packet_eq,htime] at hg
  have hCsp : 0≤localSpatialErrorConstant C (8/alpha+1) := by
    unfold localSpatialErrorConstant
    positivity
  have hCt : 0≤localTimeErrorConstant C (8/alpha+1) := by
    unfold localTimeErrorConstant
    positivity
  have hells : L*s≤ell := packetWidth_ge_cubeScale hLp.le
  have helld : L*Real.sqrt d≤ell := packetWidth_ge_biasScale hLp.le hs.le hbD
  have hscl := errorScale_uniform (L:=L/2) (ell:=ell/2) (s:=s) (d:=d) (n:=(n:ℝ))
    (by linarith only [hL]) hs hd hs3
    (by linarith only [hells]) (by linarith only [helld])
  have hscl' : (n:ℝ)/(ell/2)^3+Real.log (n:ℝ)/(ell/2)+4*d^2/(ell/2)^4+
      4*d/(ell/2)^2+4/(ell/2)≤36/L^2+2*(Real.log (n:ℝ)+4)/ell := by
    convert hscl using 1 <;> ring
  have hc := cubeScale_ratio hLp hs hells
  rw [←hs3] at hc
  have hcube : (n:ℝ)/ell^3≤1/L^2 := by
    apply hc.trans
    apply one_div_le_one_div_of_le (sq_pos_of_pos hLp)
    nlinarith only [hL,sq_nonneg L]
  have hlogpos : 0≤Real.log (n:ℝ)+4 := by
    have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    linarith [Real.log_nonneg hn1]
  have hlog := div_le_div_of_nonneg_left hlogpos (mul_pos hLp hs) hells
  apply hg.trans
  have hsp := mul_le_mul_of_nonneg_left hscl' (show 0≤8*localSpatialErrorConstant C (8/alpha+1) by positivity)
  have hti := mul_le_mul_of_nonneg_left hcube hCt
  have hlo := mul_le_mul_of_nonneg_left hlog (show 0≤16*localSpatialErrorConstant C (8/alpha+1) by positivity)
  dsimp only [d] at hsp
  linear_combination hsp+hti+hlo

#print axioms concrete_transport_uniform_bound
end
end AiMath.Quantum.Hamming
