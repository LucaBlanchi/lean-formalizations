module

public import AiMath.QuantumHammingUniformWalkCleanup
public import AiMath.QuantumHammingPreparationGeometry
public import AiMath.QuantumHammingDimensionGeometry
public import AiMath.QuantumHammingRadialScalarBridge
public import AiMath.QuantumHammingCleanupEndpoint
public import AiMath.QuantumHammingPacketRepresentation
public import AiMath.QuantumHammingParameterAsymptotic

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable
noncomputable section

/-- All these parameters are functions of the stored estimate, not the
unknown oracle input. -/
def coarseBiasBound (n : ℕ) (bhat : ℝ) : ℝ := |bhat|+4*(cubeScale n)^2

def concreteCoinError (n : ℕ) (alpha : ℝ) : ℝ :=
  8/cubeScale n+24/(alpha*cubeScale n)

/-- The good-estimator event is only an analysis predicate. No algorithm
checks this event or uses the true bias in a free gate. -/
def coarseBiasPromise (n : ℕ) (bhat : ℝ) (x : Cube n) : Prop :=
  |bhat-radialBias x|≤4*(cubeScale n)^2

theorem coarseBiasPromise_bounds {n : ℕ} {bhat : ℝ} {x : Cube n}
    (hx : coarseBiasPromise n bhat x) :
    |radialBias x|≤coarseBiasBound n bhat ∧
      coarseBiasBound n bhat-|radialBias x|≤8*(cubeScale n)^2 := by
  have h1:=abs_add_le bhat (radialBias x-bhat)
  have h2:=abs_add_le (radialBias x) (bhat-radialBias x)
  have hsum1 : bhat+(radialBias x-bhat)=radialBias x := by ring
  have hsum2 : radialBias x+(bhat-radialBias x)=bhat := by ring
  rw [hsum1] at h1
  rw [hsum2] at h2
  rw [abs_sub_comm (radialBias x) bhat] at h1
  dsimp only [coarseBiasPromise] at hx
  dsimp only [coarseBiasBound]
  constructor <;> linarith

/-- Concrete packet control from the estimator event and known geometric
guards. Only `hwalk` is the analytic transport norm estimate. -/
def concrete_packet_control (n : ℕ) (hn : 0<n) (alpha ell bhat epsWalk : ℝ)
    (ha : 0<alpha) (ha1 : alpha≤1) (hell : 8≤ell)
    (hsmall : 6*ell≤alpha*(n:ℝ)/2)
    (hD : coarseBiasBound n bhat≤(1-alpha)*(n:ℝ))
    (hwalk : ∀x,coarseBiasPromise n bhat x →
      ‖(matchingRealWalk n x)^[evenWalkTime n (coarseBiasBound n bhat) ell]
          (sampledPhysicalPacket n x (discretePacketProfile (n+1) ell))-
        sampledPhysicalPacket n x (zeroExtendedTransportProfile n (radialBias x)
          (initialProfile n (radialBias x) (discretePacketProfile (n+1) ell))
          (evenWalkTime n (coarseBiasBound n bhat) ell : ℝ))‖≤epsWalk) :
    PacketAnalyticControl n (Nat.ceil (2*ell)) (evenWalkTime n (coarseBiasBound n bhat) ell)
      (16/(alpha*cubeScale n)) bhat
      (cleanupParameter alpha ell (coarseBiasBound n bhat) (cubeScale n))
      (concreteCoinError n alpha) epsWalk
      (fun j => discretePacketProfile (n+1) ell (j.val:ℝ))
      (fun k => beta n bhat (k.val:ℝ)) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hs:=cubeScale_pos hn
  have hscale : (n:ℝ)=(cubeScale n)^3 := (cubeScale_cubed n).symm
  have hhat : |bhat|≤coarseBiasBound n bhat := by unfold coarseBiasBound; nlinarith [sq_nonneg (cubeScale n),abs_nonneg bhat]
  have hceil:=Nat.ceil_lt_add_one (by linarith : 0≤2*ell)
  have hge:=Nat.le_ceil (2*ell)
  refine {
    promise:=coarseBiasPromise n bhat
    target:=fun x=>sampledRadialPacket n x (zeroExtendedTransportProfile n (radialBias x)
      (initialProfile n (radialBias x) (discretePacketProfile (n+1) ell))
      (evenWalkTime n (coarseBiasBound n bhat) ell : ℝ))
    sites:=?_
    close:=?_
    coin:=?_
    walk:=?_
    good:=?_ }
  · intro x hx
    have hb:=(coarseBiasPromise_bounds hx).1
    have hm:=radialMinority_eq_wall x
    have hR : (Nat.ceil (2*ell):ℝ)≤
        ((min (colorSet x false).card (colorSet x true).card:ℕ):ℝ) := by
      rw [hm]
      nlinarith
    exact_mod_cast hR
  · intro x hx k
    have hb:=(coarseBiasPromise_bounds hx).1
    have hj : (k.val:ℝ)<2*ell := (Nat.lt_ceil).mp k.isLt
    have hm:=radialMinority_eq_wall x
    have hji : k.val<min (colorSet x false).card (colorSet x true).card := by
      have hh : (k.val:ℝ)<((min (colorSet x false).card (colorSet x true).card:ℕ):ℝ) := by
        rw [hm];nlinarith
      exact_mod_cast hh
    rw [radialBeta_eq_analytic n k.val x hji]
    have he:=initial_site_bias_error hnR ha ha1 (by linarith : 0≤ell) hsmall hD
      (Nat.cast_nonneg k.val) hj.le hb hhat (show |radialBias x-bhat|≤4*(cubeScale n)^2 by
        simpa only [coarseBiasPromise,abs_sub_comm] using hx)
    refine he.1.trans_eq ?_
    rw [hscale]
    field_simp [ha.ne',hs.ne']
    <;> ring
  · intro x hx j hj
    have hb:=(coarseBiasPromise_bounds hx).1
    have hband:=discretePacketProfile_band (by linarith : 0<ell) hj
    have he:=initial_site_coin_error hnR ha ha1 (by linarith : 0≤ell) hsmall hD
      (Nat.cast_nonneg j.val) hband.2 hhat hb hx
    refine he.trans_eq ?_
    unfold concreteCoinError
    rw [hscale]
    field_simp [ha.ne',hs.ne']
    <;> ring
  · intro x hx
    have hb:=(coarseBiasPromise_bounds hx).1
    have hw : 3*ell≤((n:ℝ)-|radialBias x|)/2 := by nlinarith
    rw [←discretePacket_full_representation x (by linarith : 0<ell) hw]
    exact hwalk x hx
  · intro x hx r hr M hC hcard
    have hb:=(coarseBiasPromise_bounds hx).1
    have hgood:=(coarseBiasPromise_bounds hx).2
    have hD0 : 0≤coarseBiasBound n bhat := by unfold coarseBiasBound; nlinarith [sq_nonneg (cubeScale n),abs_nonneg bhat]
    have hgap : 2*ell<((n:ℝ)-|radialBias x|)/2 := by nlinarith
    have hprofile : ∀z,initialProfile n (radialBias x) (discretePacketProfile (n+1) ell) z≠0 →
        initialRemaining n |radialBias x| (2*ell)≤z ∧
          z≤ initialRemaining n |radialBias x| ell := by
      intro z hz
      exact initialProfile_band hgap (fun _ hz=>discretePacketProfile_band (by linarith) hz) hz
    exact transportedPacket_matching_good x _
      (cleanupParameter_nonneg ha (by linarith) hD0 hs) hprofile
      (stopping_endpoint_known_parameter hs hscale ha ha1 (abs_nonneg _) hb hD
        (by linarith) hsmall hgood) r hr M hC hcard

/-- The remaining transport input is a norm bound on specified states under
an already constructed physical walk, not a counting-algorithm hypothesis. -/
def concreteTransportDefect (n : ℕ) (ell bhat epsWalk : ℝ) : Prop :=
  ∀x,coarseBiasPromise n bhat x →
    ‖(matchingRealWalk n x)^[evenWalkTime n (coarseBiasBound n bhat) ell]
        (sampledPhysicalPacket n x (discretePacketProfile (n+1) ell))-
      sampledPhysicalPacket n x (zeroExtendedTransportProfile n (radialBias x)
        (initialProfile n (radialBias x) (discretePacketProfile (n+1) ell))
        (evenWalkTime n (coarseBiasBound n bhat) ell : ℝ))‖≤epsWalk

def concreteChildError (n R J : ℕ) (alpha epsWalk : ℝ) : ℝ :=
  (Real.sqrt (2*((R:ℝ)*(Real.pi^2/(2*(alpha/2)^2)*(16/(alpha*cubeScale n))^2)))+
    concreteCoinError n alpha+epsWalk)^2+(1/8:ℝ)^J

/-- One operational child for a known coarse estimate. The count m depends
only on alpha, before dimension, width and estimate. Geometric guards are
known-parameter inequalities; the only analytic input is the explicit
transport defect. -/
theorem uniform_concrete_walk_child (alpha : ℝ) (ha : 0<alpha) (ha1 : alpha≤1) :
    ∃m:ℕ,∀n:ℕ,∀hn:0<n,∀ell bhat:ℝ,
      8≤ell → 6*ell≤alpha*(n:ℝ)/2 →
      coarseBiasBound n bhat≤(1-alpha)*(n:ℝ) → 2*ell<(n:ℝ)+1 →
      16/(alpha*cubeScale n)≤alpha/8 →
      ∀J:ℕ,∀epsWalk:ℝ,0≤epsWalk → concreteTransportDefect n ell bhat epsWalk →
      ConditionalWeightReadout n
        (Nat.ceil (2*ell)*(2*m+1)+evenWalkTime n (coarseBiasBound n bhat) ell+
          Nat.ceil (recoveryCost J*(cleanupParameter alpha ell (coarseBiasBound n bhat) (cubeScale n)+1)))
        (concreteChildError n (Nat.ceil (2*ell)) J alpha epsWalk)
        (coarseBiasPromise n bhat) := by
  obtain ⟨m,hm⟩:=uniform_prepared_walk_matching_count (alpha/2) (by positivity) (by linarith)
  refine ⟨m,?_⟩
  intro n hn ell bhat hell hsmall hD hDim hEta J epsWalk hWalk hTransport
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hs:=cubeScale_pos hn
  have hhat : |bhat|≤coarseBiasBound n bhat := by unfold coarseBiasBound; nlinarith [sq_nonneg (cubeScale n),abs_nonneg bhat]
  let coeff : Fin (n+1) → ℝ := fun j=>discretePacketProfile (n+1) ell (j.val:ℝ)
  have hmass : (∑j,(coeff j)^2)=1 := by
    exact discretePacketProfile_mass hell (by simpa only [Nat.cast_add,Nat.cast_one] using hDim)
  have hsupp : ∀j,Nat.ceil (2*ell)<j.val → coeff j=0 := by
    intro j hj
    by_contra hh
    have hb:=discretePacketProfile_band (by linarith : 0<ell) hh
    have hceil:=Nat.le_ceil (2*ell)
    have hjR : (Nat.ceil (2*ell):ℝ)<(j.val:ℝ) := by exact_mod_cast hj
    linarith
  have hβ : ∀k:Fin (Nat.ceil (2*ell)),alpha/2≤beta n bhat (k.val:ℝ) := by
    intro k
    exact initial_site_beta_lower hnR ha ha1 (by linarith) hsmall hD
      (Nat.cast_nonneg k.val) ((Nat.lt_ceil).mp k.isLt).le hhat
  have hdom : ∀j,coeff j≠0 → 0<(n:ℝ)-2*j.val ∧ |bhat|<(n:ℝ)-2*j.val := by
    intro j hj
    have hb:=discretePacketProfile_band (by linarith : 0<ell) hj
    have hh:=initial_site_margin hnR ha ha1 (by linarith) hsmall hD
      (Nat.cast_nonneg j.val) hb.2 hhat
    exact ⟨by linarith [hh.1],hh.2.1⟩
  have hD0 : 0≤coarseBiasBound n bhat := by unfold coarseBiasBound; nlinarith [sq_nonneg (cubeScale n),abs_nonneg bhat]
  exact hm n (Nat.ceil (2*ell)) hn (16/(alpha*cubeScale n)) (by positivity)
    (by linarith) coeff hmass hsupp (fun k=>beta n bhat (k.val:ℝ)) hβ bhat hdom
    (evenWalkTime n (coarseBiasBound n bhat) ell) J
    (cleanupParameter alpha ell (coarseBiasBound n bhat) (cubeScale n))
    (cleanupParameter_nonneg ha (by linarith) hD0 hs) (concreteCoinError n alpha) epsWalk
    (by unfold concreteCoinError;positivity) hWalk
    (concrete_packet_control n hn alpha ell bhat epsWalk ha ha1 hell hsmall hD hTransport)

/-- The actual width selected from the known estimate. This specialization
retains the same m(alpha), rather than selecting a constant after n or D. -/
theorem uniform_packetWidth_walk_child (alpha : ℝ) (ha : 0<alpha) (ha1 : alpha≤1) :
    ∃m:ℕ,∀n:ℕ,∀hn:0<n,∀L bhat:ℝ,
      let ell:=packetWidth L (cubeScale n) (coarseBiasBound n bhat)
      8≤ell → 6*ell≤alpha*(n:ℝ)/2 →
      coarseBiasBound n bhat≤(1-alpha)*(n:ℝ) → 2*ell<(n:ℝ)+1 →
      16/(alpha*cubeScale n)≤alpha/8 →
      ∀J:ℕ,∀epsWalk:ℝ,0≤epsWalk → concreteTransportDefect n ell bhat epsWalk →
      ConditionalWeightReadout n
        (Nat.ceil (2*ell)*(2*m+1)+evenWalkTime n (coarseBiasBound n bhat) ell+
          Nat.ceil (recoveryCost J*(cleanupParameter alpha ell (coarseBiasBound n bhat) (cubeScale n)+1)))
        (concreteChildError n (Nat.ceil (2*ell)) J alpha epsWalk)
        (coarseBiasPromise n bhat) := by
  obtain ⟨m,hm⟩:=uniform_concrete_walk_child alpha ha ha1
  exact ⟨m,fun n hn L bhat=>hm n hn (packetWidth L (cubeScale n) (coarseBiasBound n bhat)) bhat⟩

#print axioms uniform_packetWidth_walk_child

end
end AiMath.Quantum.Hamming
