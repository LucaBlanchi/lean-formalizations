module

public import AiMath.QuantumHammingConsistencyPacketJets

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- Source D1, defined by actual derivatives of the scalar components. -/
def differentialFirst (n b : ℝ) (up down : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (-deriv (fun y => beta n b y*up y) x-deriv (mu n b) x*down x,
   -beta n b x*deriv down x)

/-- Source D2, including Taylor's factor 1/2. -/
def differentialSecond (n b : ℝ) (up down : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  ((deriv (deriv (fun y => beta n b y*up y)) x+
      deriv (deriv (mu n b)) x*down x)/2,
   -beta n b x*deriv (deriv down) x/2)

private theorem product_second {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y => f y*g y)) x=
      deriv (deriv f) x*g x+2*deriv f x*deriv g x+f x*deriv (deriv g) x := by
  have hh := iteratedDeriv_mul hf hg
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hh
  convert hh using 1 <;> first | rfl | ring

private theorem deriv_spec {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt

private theorem deriv_two_spec {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hh : ContDiffAt ℝ 1 (deriv f) x := hf.derivWithin (by norm_num)
  exact (hh.differentiableAt (by norm_num)).hasDerivAt

theorem differentialFirst_eq_jet {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {up down : ℝ → ℝ} (hup : DifferentiableAt ℝ up x) :
    differentialFirst n b up down x=
      D1Jet (beta n b x) (deriv (beta n b) x) (deriv (mu n b) x)
        (up x,down x) (deriv up x,deriv down x) := by
  have hB : DifferentiableAt ℝ (beta n b) x := (hasDerivAt_beta hr hb).differentiableAt
  have hh := hB.hasDerivAt.mul hup.hasDerivAt
  apply Prod.ext
  · dsimp [differentialFirst,D1Jet]
    change -deriv (beta n b*up) x-deriv (mu n b) x*down x=_
    rw [hh.deriv]
    ring
  · rfl

theorem differentialSecond_eq_jet {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {up down : ℝ → ℝ} (hup : ContDiffAt ℝ 2 up x) :
    differentialSecond n b up down x=
      D2Jet (beta n b x) (deriv (beta n b) x) (deriv (deriv (beta n b)) x)
        (deriv (deriv (mu n b)) x)
        (up x,down x) (deriv up x,deriv down x)
        (deriv (deriv up) x,deriv (deriv down) x) := by
  have hB : ContDiffAt ℝ 2 (beta n b) x := (contDiffAt_beta hr hb).of_le (by simp)
  apply Prod.ext
  · dsimp [differentialSecond,D2Jet]
    rw [product_second hB hup]
    ring
  · rfl

theorem hasDerivAt_differentialFirst_up {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {up down : ℝ → ℝ} (hup : ContDiffAt ℝ 2 up x) (hdown : ContDiffAt ℝ 2 down x) :
    HasDerivAt (fun y => (differentialFirst n b up down y).1)
      ((D1JetDeriv (beta n b x) (deriv (beta n b) x) (deriv (deriv (beta n b)) x)
        (deriv (mu n b) x) (deriv (deriv (mu n b)) x)
        (up x,down x) (deriv up x,deriv down x)
        (deriv (deriv up) x,deriv (deriv down) x)).1) x := by
  have hB : ContDiffAt ℝ 2 (beta n b) x := (contDiffAt_beta hr hb).of_le (by simp)
  have hM : ContDiffAt ℝ 2 (mu n b) x := (contDiffAt_mu hr.ne').of_le (by simp)
  have ht := (deriv_two_spec (hB.mul hup)).neg.sub
    ((deriv_two_spec hM).mul (deriv_spec hdown))
  convert ht using 1
  · rfl
  · dsimp [D1JetDeriv]
    rw [product_second hB hup]
    ring

theorem hasDerivAt_differentialFirst_down {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {up down : ℝ → ℝ} (hdown : ContDiffAt ℝ 2 down x) :
    HasDerivAt (fun y => (differentialFirst n b up down y).2)
      ((D1JetDeriv (beta n b x) (deriv (beta n b) x) (deriv (deriv (beta n b)) x)
        (deriv (mu n b) x) (deriv (deriv (mu n b)) x)
        (up x,down x) (deriv up x,deriv down x)
        (deriv (deriv up) x,deriv (deriv down) x)).2) x := by
  have hB : ContDiffAt ℝ 2 (beta n b) x := (contDiffAt_beta hr hb).of_le (by simp)
  have ht := ((deriv_spec hB).mul (deriv_two_spec hdown)).neg
  convert ht using 1
  · ext y
    dsimp [differentialFirst]
    ring
  · dsimp [D1JetDeriv]
    ring

/-- Actual D1 squared, obtained from product/derivative rules, equals the
finite jet expression used in the coefficient calculation. -/
theorem differentialFirst_square_eq_jet {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {up down : ℝ → ℝ} (hup : ContDiffAt ℝ 2 up x) (hdown : ContDiffAt ℝ 2 down x) :
    differentialFirst n b (fun y => (differentialFirst n b up down y).1)
      (fun y => (differentialFirst n b up down y).2) x=
      D1Jet (beta n b x) (deriv (beta n b) x) (deriv (mu n b) x)
        (D1Jet (beta n b x) (deriv (beta n b) x) (deriv (mu n b) x)
          (up x,down x) (deriv up x,deriv down x))
        (D1JetDeriv (beta n b x) (deriv (beta n b) x) (deriv (deriv (beta n b)) x)
          (deriv (mu n b) x) (deriv (deriv (mu n b)) x)
          (up x,down x) (deriv up x,deriv down x)
          (deriv (deriv up) x,deriv (deriv down) x)) := by
  have h1 := hasDerivAt_differentialFirst_up hr hb hup hdown
  have h2 := hasDerivAt_differentialFirst_down (up:=up) hr hb hdown
  rw [differentialFirst_eq_jet hr hb h1.differentiableAt]
  rw [h1.deriv,h2.deriv]
  have h0 := differentialFirst_eq_jet (down:=down) hr hb (hup.differentiableAt (by norm_num))
  change D1Jet _ _ _ (differentialFirst n b up down x) _=_
  rw [h0]

#print axioms differentialSecond_eq_jet
#print axioms differentialFirst_square_eq_jet

end
end AiMath.Quantum.Hamming
