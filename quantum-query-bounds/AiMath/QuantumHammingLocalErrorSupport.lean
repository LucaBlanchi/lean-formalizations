module

public import AiMath.QuantumHammingConsistencyTimeMatch
public import AiMath.QuantumHammingGridDerivativeSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def scalarErrorBand (a c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ c

def vectorErrorBand (a c : ℝ) (u : ℝ → ℝ × ℝ) : Prop :=
  ∀ x, u x ≠ 0 → a ≤ x ∧ x ≤ c

private theorem scalar_zero_outside {a c x : ℝ} {f : ℝ → ℝ}
    (hf : scalarErrorBand a c f) (hout : ¬(a ≤ x ∧ x ≤ c)) : f x=0 := by
  by_contra hn
  exact hout (hf x hn)

private theorem vector_zero_outside {a c x : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) (hout : ¬(a ≤ x ∧ x ≤ c)) : u x=0 := by
  by_contra hn
  exact hout (hu x hn)

private theorem vector_band_of_vanishing {a c : ℝ} {u : ℝ → ℝ × ℝ}
    (h : ∀ x, ¬(a ≤ x ∧ x ≤ c) → u x=0) : vectorErrorBand a c u := by
  intro x hn
  by_contra hout
  exact hn (h x hout)

private theorem vector_component_band {a c : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) :
    scalarErrorBand a c (fun x => (u x).1) ∧ scalarErrorBand a c (fun x => (u x).2) := by
  constructor
  · intro x hn
    apply hu x
    intro hz
    exact hn (by change (u x).1=0; rw [hz]; rfl)
  · intro x hn
    apply hu x
    intro hz
    exact hn (by change (u x).2=0; rw [hz]; rfl)

private theorem scalar_band_mul {a c : ℝ} {f : ℝ → ℝ}
    (hf : scalarErrorBand a c f) (g : ℝ → ℝ) :
    scalarErrorBand a c (fun x => g x*f x) := by
  intro x hn
  apply hf x
  intro hz
  exact hn (by simpa only [hz,mul_zero])

private theorem scalar_band_deriv {a c : ℝ} {f : ℝ → ℝ}
    (hf : scalarErrorBand a c f) : scalarErrorBand a c (deriv f) := by
  simpa only [scalarErrorBand,iteratedDeriv_one] using iteratedDeriv_support_band hf 1

theorem vectorErrorBand_mono {a c A C : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) (ha : A ≤ a) (hc : c ≤ C) : vectorErrorBand A C u := by
  intro x hn
  exact ⟨ha.trans (hu x hn).1,(hu x hn).2.trans hc⟩

theorem vectorErrorBand_add {a c : ℝ} {u v : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) (hv : vectorErrorBand a c v) : vectorErrorBand a c (u+v) := by
  apply vector_band_of_vanishing
  intro x hout
  simp only [Pi.add_apply,vector_zero_outside hu hout,vector_zero_outside hv hout,add_zero]

theorem vectorErrorBand_sub {a c : ℝ} {u v : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) (hv : vectorErrorBand a c v) : vectorErrorBand a c (u-v) := by
  apply vector_band_of_vanishing
  intro x hout
  simp only [Pi.sub_apply,vector_zero_outside hu hout,vector_zero_outside hv hout,sub_self]

theorem vectorPacket_errorBand {a c n b : ℝ} {f : ℝ → ℝ}
    (hf : scalarErrorBand a c f) : vectorErrorBand a c (vectorPacket n b f) := by
  intro x hn
  apply hf x
  intro hz
  exact hn (by simp [vectorPacket,hz])

theorem vectorCoin_errorBand {a c n b : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) : vectorErrorBand a c (vectorCoin n b u) := by
  apply vector_band_of_vanishing
  intro x hout
  simp [vectorCoin,coinAt,vector_zero_outside hu hout]

/-- Actual differentiation preserves the enclosing support band. The
proof uses zero germs outside the band and does not assume global
smoothness of the coefficients or of the input field. -/
theorem vectorFirst_errorBand {a c n b : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) : vectorErrorBand a c (vectorFirst n b u) := by
  have hcomp := vector_component_band hu
  have hβD := scalar_band_deriv (scalar_band_mul hcomp.1 (beta n b))
  have hdD := scalar_band_deriv hcomp.2
  apply vector_band_of_vanishing
  intro x hout
  have hβ0 := scalar_zero_outside hβD hout
  have hd0 := scalar_zero_outside hcomp.2 hout
  have hdD0 := scalar_zero_outside hdD hout
  simp [vectorFirst,differentialFirst,hβ0,hd0,hdD0]

theorem vectorSecond_errorBand {a c n b : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) : vectorErrorBand a c (vectorSecond n b u) := by
  have hcomp := vector_component_band hu
  have hβDD := scalar_band_deriv (scalar_band_deriv (scalar_band_mul hcomp.1 (beta n b)))
  have hdDD := scalar_band_deriv (scalar_band_deriv hcomp.2)
  apply vector_band_of_vanishing
  intro x hout
  have hβ0 := scalar_zero_outside hβDD hout
  have hd0 := scalar_zero_outside hcomp.2 hout
  have hdDD0 := scalar_zero_outside hdDD hout
  simp [vectorSecond,differentialSecond,hβ0,hd0,hdDD0]

theorem radialStride_errorBand {a c n b h : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) :
    vectorErrorBand (a-|h|) (c+|h|) (radialStride n b h u) := by
  apply vector_band_of_vanishing
  intro x hout
  have hz : ∀ y, |y-x| ≤ |h| → u y=0 := by
    intro y hy
    apply vector_zero_outside hu
    intro hyband
    apply hout
    obtain ⟨hl,hh⟩ := abs_le.mp hy
    constructor <;> linarith [hyband.1,hyband.2]
  have hm := hz (x-h) (by rw [show (x-h)-x=-h by ring,abs_neg])
  have hp := hz (x+h) (by rw [show (x+h)-x=h by ring])
  have h0 := hz x (by simp)
  simp [radialStride,hm,hp,h0]

theorem vectorSpatialRemainder_errorBand {a c n b : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) :
    vectorErrorBand (a-1) (c+1) (vectorSpatialRemainder n b u) := by
  have hV : vectorErrorBand (a-1) (c+1) (radialStride n b 1 u) := by
    simpa only [abs_one] using radialStride_errorBand (n:=n) (b:=b) (h:=1) hu
  have hC := vectorErrorBand_mono (vectorCoin_errorBand (n:=n) (b:=b) hu)
    (by linarith : a-1 ≤ a) (by linarith : c ≤ c+1)
  have hD1 := vectorErrorBand_mono (vectorFirst_errorBand (n:=n) (b:=b) hu)
    (by linarith : a-1 ≤ a) (by linarith : c ≤ c+1)
  have hD2 := vectorErrorBand_mono (vectorSecond_errorBand (n:=n) (b:=b) hu)
    (by linarith : a-1 ≤ a) (by linarith : c ≤ c+1)
  exact vectorErrorBand_sub (vectorErrorBand_sub (vectorErrorBand_sub hV hC) hD1) hD2

/-- The complete actual two-step residual is localized within two lattice
sites of the actual packet. No error-size or coefficient-regularity
hypothesis is used to infer this support. -/
theorem vectorTwoStepRemainder_errorBand {a c n b : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : vectorErrorBand a c u) :
    vectorErrorBand (a-2) (c+2) (vectorTwoStepRemainder n b u) := by
  have hR := vectorSpatialRemainder_errorBand (n:=n) (b:=b) hu
  have hVR : vectorErrorBand (a-2) (c+2)
      (radialStride n b 1 (vectorSpatialRemainder n b u)) := by
    have h := radialStride_errorBand (n:=n) (b:=b) (h:=1) hR
    simpa only [abs_one,sub_sub,add_assoc,show (1:ℝ)+1=2 by norm_num] using h
  have hRC := vectorErrorBand_mono
    (vectorSpatialRemainder_errorBand (n:=n) (b:=b) (vectorCoin_errorBand (n:=n) (b:=b) hu))
    (by linarith : a-2 ≤ a-1) (by linarith : c+1 ≤ c+2)
  have hD1 := vectorFirst_errorBand (n:=n) (b:=b) hu
  have hVD1 := vectorErrorBand_mono (radialStride_errorBand (n:=n) (b:=b) (h:=1) hD1)
    (by norm_num <;> linarith : a-2 ≤ a-|(1:ℝ)|)
    (by norm_num <;> linarith : c+|(1:ℝ)| ≤ c+2)
  have hCD1 := vectorErrorBand_mono (vectorCoin_errorBand (n:=n) (b:=b) hD1)
    (by linarith : a-2 ≤ a) (by linarith : c ≤ c+2)
  have hDD1 := vectorErrorBand_mono (vectorFirst_errorBand (n:=n) (b:=b) hD1)
    (by linarith : a-2 ≤ a) (by linarith : c ≤ c+2)
  have hD2 := vectorSecond_errorBand (n:=n) (b:=b) hu
  have hVD2 := vectorErrorBand_mono (radialStride_errorBand (n:=n) (b:=b) (h:=1) hD2)
    (by norm_num <;> linarith : a-2 ≤ a-|(1:ℝ)|)
    (by norm_num <;> linarith : c+|(1:ℝ)| ≤ c+2)
  have hCD2 := vectorErrorBand_mono (vectorCoin_errorBand (n:=n) (b:=b) hD2)
    (by linarith : a-2 ≤ a) (by linarith : c ≤ c+2)
  exact vectorErrorBand_add
    (vectorErrorBand_add (vectorErrorBand_add hVR hRC)
      (vectorErrorBand_sub (vectorErrorBand_sub hVD1 hCD1) hDD1))
    (vectorErrorBand_sub hVD2 hCD2)

#print axioms vectorFirst_errorBand
#print axioms vectorSecond_errorBand
#print axioms radialStride_errorBand
#print axioms vectorSpatialRemainder_errorBand
#print axioms vectorTwoStepRemainder_errorBand
end
end AiMath.Quantum.Hamming
