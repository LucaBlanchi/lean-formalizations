module

public import AiMath.QuantumHammingStoppingTime
public import AiMath.QuantumHammingCleanupEndpoint
public import AiMath.QuantumHammingPacketWidth
public import AiMath.QuantumRecoveryCost

@[expose] public section

namespace AiMath.Quantum.Hamming
open AiMath.Quantum
noncomputable section

/-- Explicit constants for the known query caps. The amplification depth m
and repetition count J are fixed before n and the coarse label D. -/
def walkChildCoefficient (alpha L : ℝ) (m J : ℕ) : ℝ :=
  let a:=2*(2*(m:ℝ)+1)+8*recoveryCost J/alpha
  let b:=16*recoveryCost J/alpha
  (b+a*L/2)^2+a*L/2+a*L

def walkChildConstant (m J : ℕ) : ℝ :=2*(m:ℝ)+1+3*recoveryCost J+1

 theorem walkChildCoefficient_nonneg {alpha L : ℝ} (ha : 0<alpha) (hL : 0≤L)
    (m J : ℕ) : 0≤walkChildCoefficient alpha L m J := by
  have hC : 0≤recoveryCost J :=le_trans (by norm_num) (recoveryCost_ge_three J)
  unfold walkChildCoefficient
  positivity

 theorem walkChildConstant_nonneg (m J : ℕ) : 0≤walkChildConstant m J := by
  have hC : 0≤recoveryCost J :=le_trans (by norm_num) (recoveryCost_ge_three J)
  unfold walkChildConstant
  positivity

/-- The negative quadratic saving is retained until all suffix costs have
been combined. This proves the cap from preparation, actual even walk time
and cleanup ceilings, rather than assuming a final cube-root budget. -/
theorem packet_walk_child_resource_bound {n s D L alpha : ℝ} (m J : ℕ)
    (hs : 0<s) (hn : n=s^3) (ha : 0<alpha) (hL : 0≤L)
    (hD : 0≤D) (hDr : D≤n-6*packetWidth L s D) :
    ((Nat.ceil (2*packetWidth L s D)*(2*m+1)+evenWalkTime n D (packetWidth L s D)+
      Nat.ceil (recoveryCost J*(cleanupParameter alpha (packetWidth L s D) D s+1))):ℝ)
      ≤n/2+walkChildCoefficient alpha L m J*s+walkChildConstant m J := by
  have hn0 : 0<n := by rw [hn]; positivity
  have hC : 0≤recoveryCost J :=le_trans (by norm_num) (recoveryCost_ge_three J)
  have hell : 0≤packetWidth L s D := by unfold packetWidth; positivity
  have hR:=Nat.ceil_lt_add_one (show 0≤2*packetWidth L s D by positivity)
  have hh:=cleanupParameter_nonneg ha hell hD hs
  have hcleanup:=Nat.ceil_lt_add_one
    (show 0≤recoveryCost J*(cleanupParameter alpha (packetWidth L s D) D s+1) by positivity)
  have hwalk:= (evenWalkTime_bounds n D (packetWidth L s D)).1.trans
    (walkSchedule_query_slack hn0 hD hell hDr)
  have hprep:=mul_le_mul_of_nonneg_right hR.le (show 0≤2*(m:ℝ)+1 by positivity)
  have hcost :
      ((Nat.ceil (2*packetWidth L s D)*(2*m+1)+evenWalkTime n D (packetWidth L s D)+
        Nat.ceil (recoveryCost J*(cleanupParameter alpha (packetWidth L s D) D s+1))):ℝ)
      ≤n/2-D^2/(4*n)+(2*(2*(m:ℝ)+1)+8*recoveryCost J/alpha)*packetWidth L s D+
        (16*recoveryCost J/alpha)*D/s+0*s+walkChildConstant m J := by
    push_cast
    unfold walkChildConstant
    have hid : recoveryCost J*(8*packetWidth L s D/alpha+16*D/(alpha*s)+2+1)=
        (8*recoveryCost J/alpha)*packetWidth L s D+(16*recoveryCost J/alpha)*D/s+3*recoveryCost J := by
      field_simp [ha.ne',hs.ne'] <;> ring
    have hid' : recoveryCost J*(cleanupParameter alpha (packetWidth L s D) D s+1)=
        (8*recoveryCost J/alpha)*packetWidth L s D+(16*recoveryCost J/alpha)*D/s+3*recoveryCost J := hid
    have hcleanup' :
        (Nat.ceil (recoveryCost J*(cleanupParameter alpha (packetWidth L s D) D s+1)):ℝ)≤
        (8*recoveryCost J/alpha)*packetWidth L s D+(16*recoveryCost J/alpha)*D/s+3*recoveryCost J+1 := by
      calc
        _≤recoveryCost J*(cleanupParameter alpha (packetWidth L s D) D s+1)+1 :=hcleanup.le
        _=_ := by rw [hid']
    nlinarith only [hprep,hwalk,hcleanup']
  simpa only [walkChildCoefficient,zero_add,add_zero] using
    packetWidth_joint_budget hs hD hL
      (show 0≤2*(2*(m:ℝ)+1)+8*recoveryCost J/alpha by positivity) hn hcost

/-- The skip program fits the same known cap as the walk branch, so the
classically selected children can be padded before the actual readout bind. -/
theorem skip_within_walk_child_budget {n s alpha L cost : ℝ} (m J : ℕ)
    (hn : 0≤n) (hs : 0≤s) (ha : 0<alpha) (hL : 0≤L)
    (hcost : cost≤n/4+recoveryCost J) :
    cost≤n/2+walkChildCoefficient alpha L m J*s+walkChildConstant m J := by
  have hC:=walkChildCoefficient_nonneg ha hL m J
  have hCs:=mul_nonneg hC hs
  have hr : 0≤recoveryCost J :=le_trans (by norm_num) (recoveryCost_ge_three J)
  unfold walkChildConstant
  nlinarith

/-- Adding the actual coarse counter costs only its explicit error-dependent
constant times s+1. Both resulting constants remain independent of n,D. -/
theorem packet_total_resource_bound {n s D L alpha K coarse : ℝ} (m J : ℕ)
    (hs : 0<s) (hn : n=s^3) (ha : 0<alpha) (hL : 0≤L)
    (hD : 0≤D) (hDr : D≤n-6*packetWidth L s D) (hcoarse : coarse≤K*(s+1)) :
    coarse+((Nat.ceil (2*packetWidth L s D)*(2*m+1)+evenWalkTime n D (packetWidth L s D)+
      Nat.ceil (recoveryCost J*(cleanupParameter alpha (packetWidth L s D) D s+1))):ℝ)
      ≤n/2+(walkChildCoefficient alpha L m J+K)*s+(walkChildConstant m J+K) := by
  have hchild:=packet_walk_child_resource_bound m J hs hn ha hL hD hDr
  nlinarith only [hchild,hcoarse]

/-- The extra ceiling used for the common child cap contributes one query.
This bound is the one applicable after the coarse readout selects a padded
skip/walk child. -/
theorem common_child_coarse_budget {n s alpha L K coarse : ℝ} (m J : ℕ)
    (hn : 0≤n) (hs : 0≤s) (ha : 0<alpha) (hL : 0≤L)
    (hcoarse : coarse≤K*(s+1)) :
    coarse+(Nat.ceil (n/2+walkChildCoefficient alpha L m J*s+walkChildConstant m J):ℝ)
      ≤n/2+(walkChildCoefficient alpha L m J+K)*s+(walkChildConstant m J+K+1) := by
  have hC:=walkChildCoefficient_nonneg ha hL m J
  have hB:=walkChildConstant_nonneg m J
  have hceil:=Nat.ceil_lt_add_one
    (show 0≤n/2+walkChildCoefficient alpha L m J*s+walkChildConstant m J by positivity)
  nlinarith only [hceil.le,hcoarse]

#print axioms packet_walk_child_resource_bound
#print axioms skip_within_walk_child_budget
#print axioms packet_total_resource_bound
#print axioms common_child_coarse_budget
end
end AiMath.Quantum.Hamming
