module

public import AiMath.QuantumHammingTransportJetBounds
public import AiMath.QuantumHammingTransportGradient
public import AiMath.QuantumHammingTransportSmooth

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

def localPacketHeight (ell B C : ℝ) : ℝ := C/(Real.sqrt ell*Real.sqrt B)
def localPacketRate (ell B D : ℝ) : ℝ := 1/(ell*B)+1/D

private theorem scaled_second_envelope {ell B D C : ℝ}
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C) :
    ((C/(ell^2*Real.sqrt ell))/B^2+2*(C/(ell*Real.sqrt ell))/(B*D)+
      3*(C/Real.sqrt ell)/D^2)/Real.sqrt B ≤
        3*localPacketHeight ell B C*(localPacketRate ell B D)^2 := by
  let a := 1/(ell*B)
  let b := 1/D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp : a^2+2*a*b+3*b^2 ≤ 3*(a+b)^2 := by
    nlinarith [sq_nonneg a,mul_nonneg ha hb]
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ localPacketHeight ell B C by unfold localPacketHeight; positivity)
  convert hm using 1 <;> dsimp [localPacketHeight,localPacketRate,a,b] <;>
    field_simp [hell.ne',hB.ne',hD.ne',(Real.sqrt_pos.2 hell).ne',(Real.sqrt_pos.2 hB).ne'] <;> ring

private theorem scaled_third_envelope {ell B D C : ℝ}
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C) :
    ((C/(ell^3*Real.sqrt ell))/B^3+5*(C/(ell^2*Real.sqrt ell))/(B^2*D)+
      16*(C/(ell*Real.sqrt ell))/(B*D^2)+23*(C/Real.sqrt ell)/D^3)/Real.sqrt B ≤
        23*localPacketHeight ell B C*(localPacketRate ell B D)^3 := by
  let a := 1/(ell*B)
  let b := 1/D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp : a^3+5*a^2*b+16*a*b^2+23*b^3 ≤ 23*(a+b)^3 := by
    nlinarith [pow_nonneg ha 3,mul_nonneg (sq_nonneg a) hb,mul_nonneg ha (sq_nonneg b)]
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ localPacketHeight ell B C by unfold localPacketHeight; positivity)
  convert hm using 1 <;> dsimp [localPacketHeight,localPacketRate,a,b] <;>
    field_simp [hell.ne',hB.ne',hD.ne',(Real.sqrt_pos.2 hell).ne',(Real.sqrt_pos.2 hB).ne'] <;> ring

/-- Actual transported scalar jets in one local envelope. The only
function-size input is the actual initial coordinate profile's uniform
finite-jet bound, supplied by the concrete initial-packet construction. -/
theorem transportProfile_local_jet_envelopes {n b t x ell B D C : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C)
    (hBlo : B ≤ beta n b x) (hDlo : D ≤ interiorGap n b x)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    |transportProfile n b F t x| ≤ localPacketHeight ell B C ∧
      |deriv (transportProfile n b F t) x| ≤ localPacketHeight ell B C*localPacketRate ell B D ∧
      |deriv (deriv (transportProfile n b F t)) x| ≤
        3*localPacketHeight ell B C*(localPacketRate ell B D)^2 ∧
      |deriv (deriv (deriv (transportProfile n b F t))) x| ≤
        23*localPacketHeight ell B C*(localPacketRate ell B D)^3 := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hBx := beta_pos hr hb
  have hDx := interiorGap_pos hb
  have hSx := Real.sqrt_pos.2 hBx
  have hSB := Real.sqrt_pos.2 hB
  have hSell := Real.sqrt_pos.2 hell
  have hroots := Real.sqrt_le_sqrt hBlo
  have h0 : ∀ z, |F z| ≤ C/Real.sqrt ell := by
    intro z
    simpa only [iteratedDeriv_zero,pow_zero,one_mul] using hjets 0 (by norm_num) z
  have h1 : ∀ z, |deriv F z| ≤ C/(ell*Real.sqrt ell) := by
    intro z
    simpa only [iteratedDeriv_one,pow_one] using hjets 1 (by norm_num) z
  have h2 : ∀ z, |deriv (deriv F) z| ≤ C/(ell^2*Real.sqrt ell) := by
    intro z
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hjets 2 (by norm_num) z
  have h3 : ∀ z, |deriv (deriv (deriv F)) z| ≤ C/(ell^3*Real.sqrt ell) := by
    intro z
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hjets 3 (by norm_num) z
  have hFd : HasDerivAt F (deriv F (transportCoordinate n b t x))
      (transportCoordinate n b t x) := (hF.differentiable (by simp) _).hasDerivAt
  refine ⟨?_,?_,?_,?_⟩
  · rw [transportProfile,abs_div,abs_of_pos hSx]
    calc
      _ ≤ (C/Real.sqrt ell)/Real.sqrt B := by gcongr; exact h0 _
      _ = _ := by unfold localPacketHeight; ring
  · apply (transportProfile_gradient_bound hb hFd).trans
    calc
      _ ≤ ((C/(ell*Real.sqrt ell))/B+(C/Real.sqrt ell)/D)/Real.sqrt B := by
        gcongr
        · exact h1 _
        · exact h0 _
      _ = _ := by
        dsimp [localPacketHeight,localPacketRate]
        field_simp [hell.ne',hB.ne',hD.ne',hSB.ne',hSell.ne'] <;> ring
  · apply (transportProfile_deriv_two_bound hb hF).trans
    apply le_trans ?_ (scaled_second_envelope hell hB hD hC)
    gcongr
    · exact h2 _
    · exact h1 _
    · exact h0 _
  · apply (transportProfile_deriv_three_bound hb hF).trans
    apply le_trans ?_ (scaled_third_envelope hell hB hD hC)
    gcongr
    · exact h3 _
    · exact h2 _
    · exact h1 _
    · exact h0 _

theorem zeroExtendedProfile_local_jet_envelopes {n b t x ell B D C : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C)
    (hBlo : B ≤ beta n b x) (hDlo : D ≤ interiorGap n b x)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    |zeroExtendedTransportProfile n b F t x| ≤ localPacketHeight ell B C ∧
      |deriv (zeroExtendedTransportProfile n b F t) x| ≤
        localPacketHeight ell B C*localPacketRate ell B D ∧
      |deriv (deriv (zeroExtendedTransportProfile n b F t)) x| ≤
        3*localPacketHeight ell B C*(localPacketRate ell B D)^2 ∧
      |deriv (deriv (deriv (zeroExtendedTransportProfile n b F t))) x| ≤
        23*localPacketHeight ell B C*(localPacketRate ell B D)^3 := by
  have he := zeroExtendedTransportProfile_eventuallyEq (F:=F) (t:=t) hb
  simpa only [he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq,he.deriv.deriv.deriv_eq] using
    transportProfile_local_jet_envelopes hb hell hB hD hC hBlo hDlo hF hjets

#print axioms transportProfile_local_jet_envelopes
#print axioms zeroExtendedProfile_local_jet_envelopes
end
end AiMath.Quantum.Hamming
