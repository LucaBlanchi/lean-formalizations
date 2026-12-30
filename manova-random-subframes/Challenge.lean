module
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section
noncomputable section
namespace ManovaMoments
-- Named witnesses keep numeral instances identical across independent modules.
theorem twoAtLeastTwo : Nat.AtLeastTwo (1 + 1) := by infer_instance
theorem threeAtLeastTwo : Nat.AtLeastTwo (2 + 1) := by infer_instance
theorem eightAtLeastTwo : Nat.AtLeastTwo (7 + 1) := by infer_instance
theorem twentyOneAtLeastTwo : Nat.AtLeastTwo (20 + 1) := by infer_instance
open Real Set MeasureTheory Matrix Finset PowerSeries
open scoped NNReal ComplexOrder Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev Mat (ι : Type) := Matrix ι ι ℂ

abbrev Bits (ι : Type) := ι → Bool

def prob (p : ℝ) (b : Bool) := if b then p else 1-p
def mass (p : ℝ) (b : Bits ι) : ℝ := ∏ i, prob p (b i)
def mean (p : ℝ) (f : Bits ι → ℂ) := ∑ b, (mass p b:ℂ) * f b
def bit (p : ℝ) (x : Bool) : ℂ := if x then (1:ℂ)-p else -p
def mask (p : ℝ) (b : Bits ι) : Mat ι := diagonal (fun i => bit p (b i))
def energy (A : Mat ι) : ℝ := ∑ i, ∑ j, ‖A i j‖^4
def Alternating (p : ℝ) (A : Mat ι) (r : ℕ) :=
  mean p (fun b => trace ((A * mask p b)^r))

def Flat (γ : ℝ) (P : Mat ι) : Prop :=
  Pᴴ = P ∧ P * P = P ∧ ∀ i, P i i = γ

def off (γ : ℝ) (P : Mat ι) := P - (γ:ℂ) • (1:Mat ι)
def centered (p : ℝ) (P : Mat ι) (r : ℕ) := Alternating p P r
def E (p : ℝ) (f : Bits ι → ℝ) := ∑ b, mass p b * f b
def uncenter (p : ℝ) (f : ℕ → ℂ) (r : ℕ) :=
  ∑ k ∈ range (r+1), (r.choose k:ℂ) * (p:ℂ)^k * f (r-k)

def IsMANOVA (γ p : ℝ) (a : ℕ → ℂ) : Prop :=
  let w := C (γ:ℂ) * (PowerSeries.mk (uncenter p a) - 1)
  constantCoeff w = 0 ∧ w*(1+w) = X*(C (γ:ℂ)+w)*(C (p:ℂ)+w)

def Tight (γ : ℝ) (F : Matrix κ ι ℂ) : Prop :=
  (γ:ℂ) • (F * Fᴴ) = 1 ∧ ∀ i, (Fᴴ * F) i i = 1

def coherence (F : Matrix κ ι ℂ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else ‖(Fᴴ * F) i j‖^4) / Fintype.card ι

def sample (γ : ℝ) (F : Matrix κ ι ℂ) (b : Bits ι) :=
  (γ:ℂ) • (F * mask 0 b * Fᴴ)

def moment (γ p : ℝ) (F : Matrix κ ι ℂ) (r : ℕ) :=
  mean p (fun b => trace ((sample γ F b - (p:ℂ) • (1:Mat κ))^r)) / Fintype.card κ

def rt (X : Mat κ) := (trace X).re
def Benchmark (γ p ρ e : ℝ) : Prop :=
  0 ≤ e ∧ e < 1 ∧ p*e < γ ∧ e*(1-p*e) = ρ*(1-p*e/γ)*(1-e)

def normal (X : Matrix κ ι ℂ) := (1:Mat ι)+Xᴴ*X
def erasure (p : ℝ) (B : Matrix κ ι ℂ) :=
  E p (fun b => rt (mask 0 b * (normal (B*mask 0 b))⁻¹)) /
    ((Fintype.card ι:ℝ)*p)

def signal (F : Matrix κ ι ℂ) (b : Bits ι) := (F*mask 0 b) * (F*mask 0 b)ᴴ
def logPower (F : Matrix κ ι ℂ) (b : Bits ι) (x : ℝ) :=
  Real.log ((1+(x:ℂ) • signal F b).det.re)

def capacity (p : ℝ) (F : Matrix κ ι ℂ) (x : ℝ) :=
  E p (fun b => logPower F b x) / ((Fintype.card ι:ℝ)*p)

def logLaw (γ p x : ℝ) := Real.log (1-p*x)/p - Real.log (1-x) - γ/p * Real.log (1-p*x/γ)
def lambdas (F : Matrix κ ι ℂ) := (posSemidef_self_mul_conjTranspose F).isHermitian.eigenvalues
def deviation (γ : ℝ) (F : Matrix κ ι ℂ) :=
  ∑ i, (Real.sqrt (γ*lambdas F i)-1)^2

def bitsOf (S : Finset ι) : Bits ι := fun i => decide (i∈S)
def layer (ι : Type) [Fintype ι] (k : ℕ) := powersetCard k (univ : Finset ι)
def ave (f : Finset ι → ℝ) (k : ℕ) : ℝ :=
  (∑ S ∈ layer ι k, f S) / (layer ι k).card

def uniformErasure (k : ℕ) (B : Matrix κ ι ℂ) :=
  ave (fun S => rt (mask 0 (bitsOf S) * (normal (B*mask 0 (bitsOf S)))⁻¹)) k / k

def uniformCapacity (k : ℕ) (F : Matrix κ ι ℂ) (ρ : ℝ) :=
  ave (fun S => logPower F (bitsOf S) ρ) k / k

def arc (m r x : ℝ) := Real.sqrt (r^2-(m-x)^2)

def arcMid (γ p : ℝ) := γ*(1-p)+p*(1-γ)

def radius (γ p : ℝ) := 2 * √(γ*(1-p)*p*(1-γ))

def bulk (γ p : ℝ) := Ioo (arcMid γ p-radius γ p) (arcMid γ p+radius γ p)

def weight (γ p x : ℝ) := arc (arcMid γ p) (radius γ p) x / (x*(1-x))

def sigmaLaw (γ p : ℝ) (f : ℝ → ℝ) :=
  (max (p-γ) 0*f 0 + max (p+γ-1) 0*f 1 +
    (∫ x in bulk γ p, weight γ p x * f x)/(2*π))/p

def nuLaw (γ p : ℝ) (f : ℝ → ℝ) := (1-p/γ)*f 0 + (p/γ)*sigmaLaw γ p f

def powerMatrix (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :=
  F * diagonal (fun i => (x i:ℂ)) * Fᴴ

def powerDet (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) := (1+powerMatrix F x).det.re

def tilt (h : ℝ) (b x : ℝ≥0) := 1+h*((x:ℝ)-b)

def centred (h : ℝ) (b x : ℝ≥0) := ((x:ℝ)-b)/tilt h b x

def powerCapacity (μ : Measure ℝ≥0) (F : Matrix κ ι ℂ) :=
  (∫ x, Real.log (powerDet F x) ∂Measure.pi (fun _ : ι => μ)) / Fintype.card ι

def powerLaw (μ : Measure ℝ≥0) (γ : ℝ) (b : ℝ≥0) :=
  γ * Real.log (1+b/γ) + ∫ x, Real.log (tilt (γ/(γ+b)) b x) ∂μ

def powerW (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) := (1+powerMatrix F x)⁻¹

def powerError (μ : Measure ℝ≥0) (γ : ℝ) (F : Matrix κ ι ℂ) :=
  1-γ + (∫ x, rt (powerW F x) ∂Measure.pi (fun _ : ι => μ)) / Fintype.card ι

def base (γ p ρ y : ℝ) := (1-p*y/γ)*ρ/γ

def gapSlope (γ p ρ e : ℝ) := ρ*p/γ+p+(1-p)/(1-e)^2

def rigidConstant (γ p ρ e : ℝ) :=
  (6+8*(1/(p*(1-e)))/base γ p ρ e)*gapSlope γ p ρ e/base γ p ρ e

def fac (p u e : ℝ) := 1+p*u/(1+(1-p)*u*e)

def residual (p u e : ℝ) := p*u/(1+(1-p)*u*e)*((1-p)*u)

def offFourth (A : Mat ι) := ∑ i, ∑ j, if i=j then 0 else ‖A i j‖^4

def diagCost {ι : Type} [Fintype ι] (P : Mat ι) (γ : ℝ) :=
  ∑ i, ‖P i i - γ‖^2

section
attribute [local instance] twoAtLeastTwo eightAtLeastTwo
def offCost (p u e : ℝ) :=
  8 * fac p u e ^ 4 * (1+u)^2/(p*(1-p)*u^2) + 8*(1+fac p u e)^2*residual p u e^2

def totalCost (p u e : ℝ) :=
  2*fac p u e^2+2*residual p u e^2 + offCost p u e

def flowConstant (p u e : ℝ) :=
  (1+u)*((1-p)*(1+u*e)^2+p*(1+u))/((1-p)*u^2)

def projBudget (p u e : ℝ) := totalCost p u e * flowConstant p u e

def steady (γ ρ e : ℝ) := e*γ/(ρ*(1-e))

def tightCost (γ p ρ e : ℝ) := projBudget p (ρ/γ) (steady γ ρ e)

def rowProjection (F : Matrix κ ι ℂ) := Fᴴ * (F*Fᴴ)⁻¹ * F

def stabilityCost (γ p ρ e : ℝ) :=
  rigidConstant γ p ρ e + tightCost γ p ρ e*(2+(2/p+2/(1-p))*(ρ/γ)*rigidConstant γ p ρ e)

def subframeLoss (γ : ℝ) (F : Matrix κ ι ℂ) :=
  deviation γ F + (diagCost (rowProjection F) γ + offFourth (rowProjection F))

def capGap (γ p ρ e : ℝ) (F : Matrix κ ι ℂ) := logLaw γ p e - capacity p F ρ

def mmseGap (p ρ e : ℝ) (F : Matrix κ ι ℂ) :=
  erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)

section
variable {n : ℕ} [NeZero n]

def dft (n : ℕ) (w : ℂ) : Mat (Fin n) :=
  of fun i j => w^(i.val * j.val) / Real.sqrt n

/-- The nonzero frequencies strictly below the Nyquist frequency. -/
def positiveBand (n : ℕ) [NeZero n] : Finset (Fin n) :=
  univ.filter fun k => k < -k

/-- Add both signs of the selected frequencies, and the zero mode for odd rank. -/
def harmonics (m : ℕ) (T : Finset (Fin n)) :=
  (if m%2=1 then {0} else ∅ : Finset (Fin n)) ∪ (T ∪ T.image Neg.neg)

/-- On each pair k < −k take the cosine at k and the sine at −k.
Self-inverse frequencies give the real characters. -/
def waves (n : ℕ) [NeZero n] (w : ℂ) : Mat (Fin n) :=
  of fun k j => ((if k < -k then Real.sqrt 2 * (dft n w k j).re
    else if -k < k then Real.sqrt 2 * (dft n w (-k) j).im
    else (dft n w k j).re : ℝ) : ℂ)

def harmonicFrame (m n : ℕ) [NeZero n] (T : Finset (Fin n)) (e : Fin m ≃ harmonics m T) :
    Matrix (Fin m) (Fin n) ℂ :=
  ((Real.sqrt ((m:ℝ)/n)⁻¹:ℝ):ℂ) •
    (waves n (Complex.exp (2*Real.pi*Complex.I/n))).submatrix (fun i => (e i).val) id

end

def gram (γ : ℝ) (F : Matrix κ ι ℂ) := (γ:ℂ) • (Fᴴ * F)

namespace Bias

def time (γ p y : ℝ) := y/(γ*(1-p*y))
def left (γ p t : ℝ) := 1-(1-γ)*p*t
def right (γ p t : ℝ) := 1-γ*(1-p)*t
def weight (γ p t : ℝ) := p*(1-p)*γ*(1-γ)*t^2

def elasticity (γ p t : ℝ) := (1-weight γ p t)/(left γ p t*right γ p t)

def linear (γ p : ℝ) := (1-γ)*p + γ*(1-p)
def quadratic (γ p : ℝ) := p*(1-p)*γ*(1-γ)
def discriminant (γ p ρ : ℝ) :=
  (γ+linear γ p*ρ)^2 - 4*quadratic γ p*ρ^2
def parameter (γ p ρ : ℝ) :=
  2*ρ/(γ+linear γ p*ρ+Real.sqrt (discriminant γ p ρ))
def xOf (γ p ρ : ℝ) := weight γ p (parameter γ p ρ)

def ETF (γ : ℝ) (F : Matrix κ ι ℂ) : Prop :=
  Tight γ F ∧ ∀ i j, i ≠ j → ((Fintype.card ι:ℝ)-1)*‖gram γ F i j‖^2 = γ*(1-γ)

def amplitude (n : ℕ) (γ : ℝ) := Real.sqrt (γ*(1-γ)/((n:ℝ)-1))

def phase (γ : ℝ) (P : Mat ι) :=
  ((amplitude (Fintype.card ι) γ:ℂ)⁻¹) • off γ P

def square (Q : Mat ι) : Mat ι := of fun i j => Q i j ^ 2 / Fintype.card ι

def fixedTerm (m : Option ℕ) : ℝ := if m.isSome then 1 else 0

def logBias (m : Option ℕ) (Q : Mat ι) (x : ℝ) :=
  x^3/(2*(1-x)) - Real.log ((1-(x:ℂ) • square Q).det).re / 2 -
    fixedTerm m * x/(2*(1-x))

end Bias

namespace Bias

def success (γ p t : ℝ) := γ*t/(1+γ*p*t)

def rational (m : Option ℕ) (u : ℝ) :=
  u^3/(2*(1-u)) - fixedTerm m * u/(2*(1-u))
def slopeTerm (m : Option ℕ) (u : ℝ) :=
  ((1-fixedTerm m)/(1-u)^2 - 1 - 2*u)/2

end Bias

namespace Paley

def orderAt (l : ℕ) := 42*2^l
def rankAt (l : ℕ) := 21*2^l

attribute [-instance] twoAtLeastTwo in
structure Sample (l : ℕ) where
  I : Type
  K : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [fk : Fintype K]
  [dk : DecidableEq K]
  F : ℝ → Matrix K I ℂ
  cols : Fintype.card I=orderAt l
  rows : Fintype.card K=rankAt l
  cont : Continuous F
  etf : ∀ s ∈ Set.Icc (0:ℝ) 1, Bias.ETF (1/2) (F s)

attribute [instance] Sample.fi Sample.di Sample.fk Sample.dk

def time (ρ : ℝ) := Bias.parameter (1/2) (1/2) ρ
def success (ρ : ℝ) := Bias.success (1/2) (1/2) (time ρ)
def X (ρ : ℝ) := Bias.xOf (1/2) (1/2) ρ
def multiplier (ρ : ℝ) := ρ*deriv X ρ

def u (x : ℝ) := 1+x/21
def coeff := (3200:ℝ)/42^3
def D (s x : ℝ) := (u x)^39 * ((u x)^2*(u x-x)+coeff*s*x^3)

attribute [local instance] threeAtLeastTwo twentyOneAtLeastTwo in
def D' (s x : ℝ) :=
  39*u x^38/21*(u x^2*(u x-x)+coeff*s*x^3) +
    u x^39*(2*u x/21*(u x-x)+u x^2*(1/21-1)+coeff*s*(3*x^2))

def B (m : Option ℕ) (s x : ℝ) := Bias.rational m x + x/2 - Real.log (D s x)/2
def B' (m : Option ℕ) (s x : ℝ) := Bias.slopeTerm m x + 1/2 - (D' s x/D s x)/2

def mode (uniform : Bool) : Option ℕ := if uniform then some 0 else none

def statistic {l : ℕ} (w : Sample l) (error uniform : Bool) (ρ s : ℝ) :=
  let F := w.F s
  let y := success ρ
  Fintype.card w.I*(1/2:ℝ) *
    if error then
      if uniform then uniformErasure (rankAt l) (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-y)
      else mmseGap (1/2) ρ y F
    else
      if uniform then logLaw (1/2) (1/2) y - uniformCapacity (rankAt l) F ρ
      else capGap (1/2) (1/2) ρ y F

def coefficient (error uniform : Bool) (ρ s : ℝ) :=
  if error then multiplier ρ * B' (mode uniform) s (X ρ) else B (mode uniform) s (X ρ)

end Paley

namespace ConvexLaw

def test {A : Mat ι} (ha : A.PosSemidef) (f : ℝ → ℝ) :=
  ∑ i, f (ha.isHermitian.eigenvalues i)

def subgram (F : Matrix κ ι ℂ) (b : Bits ι) := (F*mask 0 b)ᴴ * (F*mask 0 b)

omit [DecidableEq κ] in
theorem subgram_psd (F : Matrix κ ι ℂ) (b : Bits ι) :
    PosSemidef (subgram F b) := posSemidef_conjTranspose_mul_self _

def sampleTest (F : Matrix κ ι ℂ) (f : ℝ → ℝ) (b : Bits ι) := test (subgram_psd F b) f

def meanN (p : ℝ) (m : Option ℕ) (X : Bits ι → ℝ) :=
  (match m with
   | none => E p X
   | some k => ave (fun S => X (bitsOf S)) k) / (Fintype.card ι:ℝ)

def obs (p : ℝ) (m : Option ℕ) (F : Matrix κ ι ℂ) (f : ℝ → ℝ) :=
  meanN p m (fun b => sampleTest F f b)

def active (p : ℝ) (m : Option ℕ) (F : Matrix κ ι ℂ) (f : ℝ → ℝ) :=
  (obs p m F f - (1-p)*f 0)/p

end ConvexLaw

namespace ConvexLaw

def gapTerm (error : Bool) (m : Option ℕ) (γ p ρ e : ℝ) (F : Matrix κ ι ℂ) :=
  match m with
  | none => if error then mmseGap p ρ e F else capGap γ p ρ e F
  | some k => if error then uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)
      else logLaw γ p e - uniformCapacity k F ρ

end ConvexLaw

def support (b : Bits ι) := univ.filter (fun i => b i=true)
def pop (b : Bits ι) : ℝ := (support b).card

namespace Sampling

open ConvexLaw

def empirical (F : Matrix κ ι ℂ) (f : ℝ → ℝ) (b : Bits ι) :=
  (sampleTest F f b - (Fintype.card ι - pop b)*f 0)/pop b

def chance (p : ℝ) (m : Option ℕ) (A : Set (Bits ι)) :=
  (Fintype.card ι:ℝ) * meanN p m (A.indicator (fun _ => 1))

def deviationEvent (F : Matrix κ ι ℂ) (f : ℝ → ℝ) (a ε : ℝ) :=
  {b | ε ≤ |empirical F f b - a|}

end Sampling

namespace Sampling

open ConvexLaw

def success (F : Matrix κ ι ℂ) (δ : ℝ) :=
  {b | ‖subgram F b - mask 0 b‖ ≤ δ}

def leftEdge (γ p : ℝ) := (arcMid γ p-radius γ p)/γ
def rightEdge (γ p : ℝ) := if 1<p+γ then 1/γ else (arcMid γ p+radius γ p)/γ
def threshold (γ p : ℝ) := max (1-leftEdge γ p) (rightEdge γ p-1)

end Sampling

namespace Binary

open scoped Kronecker

/-- Linear circuit budget for either direction of a matrix product over ℂ.
A sparse layer costs up to a multiplication and an accumulation per nonzero.
The input and output maps in a restriction allow repeated coordinates.
Replication by an identity runs independent copies in parallel. -/
inductive Circuit : ∀ {I J : Type} [Fintype I] [Fintype J], Matrix I J ℂ → ℕ → Prop where
  | sparse {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℂ) (d : ℕ)
      (h : ∀ i, ∃ U : Finset J, U.card ≤ d ∧ ∀ j, j ∉ U → A i j = 0) :
      Circuit A (2*Fintype.card I*d)
  | mul {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix I J ℂ} {B : Matrix J K ℂ} {a b : ℕ} (u : Circuit A a) (v : Circuit B b) :
      Circuit (A*B) (a+b)
  | add {I J : Type} [Fintype I] [Fintype J]
      {A B : Matrix I J ℂ} {a b : ℕ} (u : Circuit A a) (v : Circuit B b) :
      Circuit (A+B) (a+b+Fintype.card I+Fintype.card J)
  | adj {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a) :
      Circuit Aᴴ a
  | relabel {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
      {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a) (f : K ≃ I) (g : L ≃ J) :
      Circuit (A.submatrix f g) a
  | restrict {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
      {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a) (f : K → I) (g : L → J) :
      Circuit (A.submatrix f g) (a+2*Fintype.card K+2*Fintype.card L)
  | left {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a)
      (K : Type) [Fintype K] [DecidableEq K] :
      Circuit ((1:Mat K) ⊗ₖ A) (Fintype.card K*a)
  | right {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a)
      (K : Type) [Fintype K] [DecidableEq K] :
      Circuit (A ⊗ₖ (1:Mat K)) (a*Fintype.card K)
  | mono {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a b : ℕ}
      (u : Circuit A a) (h : a ≤ b) : Circuit A b

def BinaryEntries (d : ℕ) (Z : Matrix κ ι ℂ) : Prop :=
  ∀ i j, Z i j = (Real.sqrt d:ℂ)⁻¹ ∨ Z i j = -(Real.sqrt d:ℂ)⁻¹

end Binary

namespace Noise

def cols (F : Matrix κ ι ℂ) (S : Finset ι) := F.submatrix id (Subtype.val : S → ι)
def gram (F : Matrix κ ι ℂ) (S : Finset ι) := (cols F S)ᴴ * cols F S

def b (M N x : ℝ) := log (M*(N-x)/(N*(M-x)))

def Regular (F : Matrix κ ι ℂ) (k : ℕ) := ∀ S : Finset ι, S.card=k → PosDef (gram F S)

def amplification (F : Matrix κ ι ℂ) (S : Finset ι) :=
  log (rt (gram F S)⁻¹ / S.card)

def excess (F : Matrix κ ι ℂ) (k : ℕ) :=
  ave (amplification F) k - b (Fintype.card κ) (Fintype.card ι) (k-1:ℕ)

end Noise

namespace Flow

def Law (γ p : ℝ) (u e : ℂ) : Prop :=
  (γ:ℂ) = e + p*u*e*(1-e)/(1+u*e)

def base (P : Mat ι) (u : ℂ) (b : Bits ι) := 1 + u • (P * mask 0 b * P)
def Y (P : Mat ι) (u : ℂ) (b : Bits ι) := P * (base P u b)⁻¹ * P

def variance (A : Mat ι) (e : ℂ) (b : Bits ι) :=
  ∑ i, if b i then 0 else ‖A i i-e‖^2

def reference (P : Mat ι) (γ : ℝ) := diagCost P γ + offFourth P

def loss (A : Mat ι) (e : ℂ) (b : Bits ι) :=
  variance A e b + offFourth A

end Flow

namespace Operator

/-- Midpoint operator convexity on positive semidefinite real symmetric matrices.
Continuity is imposed separately. -/
def Midpoint (f : ℝ → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ), PosSemidef A → PosSemidef B →
    PosSemidef (cfc f A + cfc f B - (2:ℝ) • cfc f ((2:ℝ)⁻¹ • (A+B)))

end Operator

def traceDefect (γ : ℝ) (F : Matrix κ ι ℂ) := ∑ i, |lambdas F i - γ⁻¹|

namespace CG

def pair (x y : ι → ℂ) := (star x ⬝ᵥ y).re
def cost (A : Mat ι) (x : ι → ℂ) := pair x (A *ᵥ x)

/-- Zero-start conjugate gradients in exact arithmetic. Once the residual
vanishes, the totalized divisions keep the iterate fixed. -/
def step (A : Mat ι) (s : (ι → ℂ) × (ι → ℂ) × (ι → ℂ)) :=
  let α := pair s.2.1 s.2.1 / cost A s.2.2
  let r := s.2.1 - (α:ℂ) • (A *ᵥ s.2.2)
  let β := pair r r / pair s.2.1 s.2.1
  (s.1 + (α:ℂ) • s.2.2, r, r + (β:ℂ) • s.2.2)

def run (A : Mat ι) (b : ι → ℂ) (j : ℕ) := (step A)^[j] (0,b,b)

end CG

namespace Legendre
def χ {N : ℕ} [Fact N.Prime] (x : ZMod N) : ℂ := quadraticChar (ZMod N) x
def symbol {N : ℕ} [Fact N.Prime] (x : ZMod N) : ℂ := if x=0 then 1 else χ x
def embed {m : ℕ} (N : ℕ) [Fact N.Prime] (i : Fin m) : ZMod N := (i.val:ZMod N)
def frame (N m d : ℕ) [Fact N.Prime] : Matrix (Fin m) (ZMod N ⊕ Fin d) ℂ :=
  of fun i => Sum.elim (fun j => (Real.sqrt m:ℂ)⁻¹ * symbol (embed N i - j))
    (fun j => (Real.sqrt m:ℂ)⁻¹ * symbol (embed N i) * symbol (embed N i - embed N j))
attribute [local instance] threeAtLeastTwo in
def budget (N d : ℕ) := 680 + 5*(d:ℝ) + 48*(3+2*Real.log N)^4
end Legendre
end

end ManovaMoments

namespace ManovaMoments
open Matrix MeasureTheory
open scoped NNReal ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem alternating_moments (A : Mat ι) (ha : ‖A‖ ≤ 1) (hd : ∀ i, A i i = 0)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (r : ℕ) :
    ‖Alternating p A (r+1)‖ ≤ 100^r*((p*(1-p))^2 * energy A) := by sorry

theorem manova_unique (γ p : ℝ) (hg : 0 < γ) : ∃! a, IsMANOVA γ p a := by sorry

theorem centered_moments [Nonempty κ] (γ p : ℝ) (hg : 0 < γ ∧ γ ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) (a : ℕ → ℂ) (ha : IsMANOVA γ p a)
    (r : ℕ) (hr : 1 ≤ r) :
    ‖moment γ p F r - a r‖ ≤ 102^r*(p*(1-p))^2*γ^3*coherence F := by sorry

theorem fourth_error [Nonempty κ] (γ p : ℝ) (hg : 0 < γ)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) (a : ℕ → ℂ) (ha : IsMANOVA γ p a) :
    ‖moment γ p F 4 - a 4‖ = (p*(1-p))^2*γ^3*coherence F := by sorry

theorem sharp_example (n : ℕ) (hn : 0 < n) :
    ∃ F : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ, Tight (1/2) F ∧ coherence F = 1/n ∧
      ∀ a, IsMANOVA (1/2) (1/2) a →
        ‖moment (1/2) (1/2) F 4 - a 4‖ = 1/(128*n) := by sorry

theorem unique_benchmark (γ p ρ : ℝ) (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hr : 0 < ρ) : ∃! e, Benchmark γ p ρ e := by sorry

theorem error_lower_bound [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    1-e ≤ erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) := by sorry

theorem capacity_upper_bound [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (_hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    capacity p F ρ ≤ logLaw γ p e := by sorry

theorem singular_rigidity [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    deviation γ F ≤ rigidConstant γ p ρ e * Fintype.card ι *
      (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) := by sorry

theorem full_rigidity [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    subframeLoss γ F ≤ stabilityCost γ p ρ e * Fintype.card ι *
      (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) := by sorry

theorem uniform_rigidity (δ R : ℝ) (hd : 0 < δ) (hR : 0 < R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (γ p ρ e : ℝ) (F : Matrix J I ℂ),
      γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R →
      (Fintype.card J:ℝ) = γ*Fintype.card I → rt (Fᴴ * F) = Fintype.card I →
      PosDef (F*Fᴴ) → Benchmark γ p ρ e →
      ∀ d ∈ ({mmseGap p ρ e F, capGap γ p ρ e F} : Set ℝ),
      c*subframeLoss γ F ≤ Fintype.card I*d ∧ Fintype.card I*d ≤ C*subframeLoss γ F := by sorry

theorem optimal_order (δ R : ℝ) (hd : 0 < δ) (hR : 0 < R) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ m n : ℕ, 0 < m → m < n → (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    (∀ (F : Matrix (Fin m) (Fin n) ℂ), rt (Fᴴ*F) = Fintype.card (Fin n) →
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ e →
      c ≤ n*mmseGap p ρ e F ∧ c ≤ n*capGap ((m:ℝ)/n) p ρ e F) ∧
    ∃ F : Matrix (Fin m) (Fin n) ℂ, PosDef (F*Fᴴ) ∧ (∀ i, (Fᴴ*F) i i = 1) ∧
      (∀ i j, (F i j).im = 0) ∧ ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) →
      ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ e →
      n*mmseGap p ρ e F ≤ A ∧ n*capGap ((m:ℝ)/n) p ρ e F ≤ A := by sorry

theorem fixed_size (δ R : ℝ) (hd : 0 < δ) (hR : 0 < R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (k : ℕ) (γ p ρ e : ℝ) (F : Matrix J I ℂ),
      γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R →
      Fintype.card I * p = (k:ℝ) →
      (Fintype.card J:ℝ) = γ*Fintype.card I → rt (Fᴴ * F) = Fintype.card I →
      PosDef (F*Fᴴ) → Benchmark γ p ρ e →
      ∀ d ∈ ({uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e),
        logLaw γ p e - uniformCapacity k F ρ} : Set ℝ),
      c*subframeLoss γ F - 24*(1+R)/δ ≤ Fintype.card I*d ∧
      Fintype.card I*d ≤ C*subframeLoss γ F + 24*(1+R)/δ := by sorry

theorem density_formula (γ p : ℝ) (hg : 0 < γ) (hr : γ < 1)
    (hp : 0 < p) (hq : p < 1) :
    MeasureTheory.IntegrableOn (weight γ p) (bulk γ p) ∧ sigmaLaw γ p (fun _ => 1)=1 ∧
    IsMANOVA γ p (fun j => (nuLaw γ p (fun x => (x-p)^j):ℂ)) ∧
    ∀ ρ e : ℝ, 0 < ρ → Benchmark γ p ρ e →
      sigmaLaw γ p (fun x => (1+ρ*(x/γ))⁻¹) = 1-e ∧
      sigmaLaw γ p (fun x => Real.log (1+ρ*(x/γ))) = logLaw γ p e := by sorry

theorem power_reference (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1) (hm : 0 < μ {x | 0 < x}) :
    ∃! b : ℝ≥0, 0 < b ∧ (∫ x, centred (γ/(γ+b)) b x ∂μ) = 0 := by sorry

theorem power_capacity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) (F : Matrix κ ι ℂ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) :
    Integrable (fun x => Real.log (powerDet F x)) (Measure.pi (fun _ : ι => μ)) ∧
    powerCapacity μ F + ((b:ℝ)/(γ+b))^2/4 * deviation γ F / Fintype.card ι ≤ powerLaw μ γ b := by sorry

theorem power_error (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (F : Matrix κ ι ℂ) (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (hf : F*Fᴴ = ((γ⁻¹:ℝ):ℂ) • (1:Mat κ)) :
    1-γ/(γ+b)*b ≤ powerError μ γ F := by sorry

theorem power_lower_rigidity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (hv : 0 < μ {x | x ≠ b}) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      subframeLoss γ F ≤ K*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by sorry

theorem power_upper_rigidity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    {R : ℝ≥0} (hm : ∀ᵐ x ∂μ, x ≤ R) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F) ≤ K * subframeLoss γ F := by sorry

theorem power_unbounded_rigidity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      powerLaw μ γ b-powerCapacity μ F ≤ K * (subframeLoss γ F/Fintype.card ι) + ε := by sorry

open Filter Topology

variable {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {δ : ℝ}

theorem power_uniform_lower (hd : 0 < δ) (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b})
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      subframeLoss γ F ≤ K*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by
  sorry

theorem power_uniform_upper (hd : 0 < δ) (hm : 0 < μ {x | 0 < x})
    (hint : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (ε : ℝ) (hε : 0 ≤ ε) (ok : 0 < ε ∨ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      powerLaw μ γ b-powerCapacity μ F ≤ K * (subframeLoss γ F/Fintype.card ι) + ε := by
  sorry

theorem power_limit (hd : 0 < δ) (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b})
    (hint : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (γ : ℕ → ℝ) (b : ℕ → ℝ≥0) (hg : ∀ n, γ n ∈ Set.Icc δ (1-δ))
    (hb : ∀ n, 0 < b n) (hc : ∀ n, ∫ t, centred (γ n/(γ n+b n)) (b n) t ∂μ = 0)
    (ι κ : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
    (F : ∀ n, Matrix (κ n) (ι n) ℂ) (hf : ∀ n, PosDef (F n*(F n)ᴴ))
    (hγ : ∀ n, (Fintype.card (κ n):ℝ) = γ n*Fintype.card (ι n))
    (he : ∀ n, rt ((F n)ᴴ * F n) = Fintype.card (ι n)) :
    Tendsto (fun n => powerLaw μ (γ n) (b n) - powerCapacity μ (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => subframeLoss (γ n) (F n)/Fintype.card (ι n)) atTop (𝓝 0) := by
  sorry

theorem fourier_frame {m n : ℕ} [NeZero n] (hm : 0 < m) (hmn : m < n) :
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
      Tight ((m:ℝ)/n) (harmonicFrame m n T e) ∧
      (∀ i j, (harmonicFrame m n T e i j).im = 0) ∧
      subframeLoss ((m:ℝ)/n) (harmonicFrame m n T e) ≤ 21400 := by sorry

theorem fourier_rates {R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) [NeZero n], 0 < m → m < n →
    (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
    let F := harmonicFrame m n T e
    Tight ((m:ℝ)/n) F ∧ (∀ i j, (F i j).im = 0) ∧ subframeLoss ((m:ℝ)/n) F ≤ 21400 ∧
    ∀ p ρ y : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ y →
      n*mmseGap p ρ y F ≤ A ∧ n*capGap ((m:ℝ)/n) p ρ y F ≤ A := by sorry

theorem power_error_square {γ : ℝ} {b : ℝ≥0} [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) :
    (powerError μ γ F - (1-γ/(γ+b)*b))^2 ≤ 4*(powerLaw μ γ b-powerCapacity μ F) := by sorry

theorem power_error_uniform (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (ε : ℝ)
    (ok : 0 < ε ∨ ε=0 ∧ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ), Tight γ F →
      powerError μ γ F - (1-γ/(γ+b)*b) ≤ Real.sqrt (K*(subframeLoss γ F/Fintype.card ι)) + ε := by sorry

theorem fourier_powers (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (ε : ℝ)
    (ok : 0 < ε ∨ ε=0 ∧ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) [NeZero n], 0 < m → m < n →
    (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
    let F := harmonicFrame m n T e
    let γ := (m:ℝ)/n
    Tight γ F ∧ (∀ i j, (F i j).im = 0) ∧ subframeLoss γ F ≤ 21400 ∧
    ∀ b : ℝ≥0, 0 < b → (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
      powerError μ γ F - (1-γ/(γ+b)*b) ∈ Set.Icc 0 (Real.sqrt (A/n)+ε) ∧
      (Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ →
       powerLaw μ γ b-powerCapacity μ F ∈ Set.Icc 0 (A/n+ε)) := by sorry

attribute [-instance] PolynormableSpace.continuousSMul in
theorem bias_parameter (γ p ρ y : ℝ) (hg : 0 < γ) (hg' : γ < 1)
    (hp : 0 < p) (hq : p < 1) (hr : 0 < ρ) (hb : Benchmark γ p ρ y) :
    Bias.xOf γ p ρ = Bias.weight γ p (Bias.time γ p y) ∧ Bias.xOf γ p ρ ∈ Set.Ioo 0 1 ∧
    HasDerivAt (Bias.xOf γ p) (2*Bias.xOf γ p ρ / Bias.elasticity γ p (Bias.time γ p y) / ρ) ρ ∧
    0 < deriv (Bias.xOf γ p) ρ := by sorry

theorem bias_spectrum (F : Matrix κ ι ℂ) (γ : ℝ) (hf : Bias.ETF γ F)
    (hg : 0 < γ) (hg' : γ < 1) (hn : 1 < Fintype.card ι)
    (x : ℝ) (hx : x ∈ Set.Ioo 0 1) (m : Option ℕ) :
    let Q := Bias.phase γ (gram γ F)
    IsHermitian (Bias.square Q) ∧ 0 < (1-(x:ℂ) • Bias.square Q).det ∧
    DifferentiableAt ℝ (Bias.logBias m Q) x := by sorry

theorem etf_bias (hd : 0 < δ) (R ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix κ ι ℂ) (γ p ρ y : ℝ), N ≤ Fintype.card ι →
    γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R →
    Benchmark γ p ρ y → Bias.ETF γ F →
    let Q := Bias.phase γ (gram γ F)
    let x := Bias.xOf γ p ρ
    |Fintype.card ι*p*capGap γ p ρ y F - Bias.logBias none Q x| ≤ ε ∧
    |Fintype.card ι*p*mmseGap p ρ y F - ρ*deriv (Bias.xOf γ p) ρ*deriv (Bias.logBias none Q) x| ≤ ε ∧
    ∀ k : ℕ, (Fintype.card ι:ℝ)*p=k →
    |Fintype.card ι*p*(logLaw γ p y - uniformCapacity k F ρ) - Bias.logBias (some k) Q x| ≤ ε ∧
    |Fintype.card ι*p*(uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-y)) -
      ρ*deriv (Bias.xOf γ p) ρ*deriv (Bias.logBias (some k) Q) x| ≤ ε := by sorry

theorem etf_continuum :
    ∃ w : ∀ l, Paley.Sample l,
    (∀ e f : Bool, ∀ ρ : ℝ, 0<ρ →
      StrictAntiOn (Paley.coefficient e f ρ) (Set.Icc (0:ℝ) 1) ∧
      ContinuousOn (Paley.coefficient e f ρ) (Set.Icc (0:ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, Tendsto (fun l => Paley.statistic (w l) e f ρ s)
        atTop (𝓝 (Paley.coefficient e f ρ s))) ∧
    ∀ e : Bool, ∃ a b : ℝ, 0<a ∧ a<b ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ ρ ∈ Set.Ioo a b,
      Paley.statistic (w l) e true ρ 1 < 0 ∧ 0 < Paley.statistic (w l) e true ρ 0 ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, Paley.statistic (w l) e true ρ s=0 := by sorry

theorem power_counterexample :
    ∃ (μ : Measure ℝ≥0) (F : Matrix (Fin 4) (Fin 8) ℂ),
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x = 1 ∨ x = 1000000000000) ∧
      μ.real {1} = 997001999999000001/997999999999002000 ∧
      μ.real {1000000000000} = 998000000001999/997999999999002000 ∧
      (∀ i, (Fᴴ*F) i i = 1) ∧
      let b : ℝ≥0 := 1001/998
      let h : ℝ := (1/2)/(1/2+b)
      (∫ x, centred h b x ∂μ) = 0 ∧ powerError μ (1/2) F < 1-h*b := by sorry

theorem convex_comparison
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hd : Tendsto (fun n => (diagCost (rowProjection (F n)) (r n) +
      offFourth (rowProjection (F n))) / Fintype.card (I n)) atTop (𝓝 0))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : ConvexOn ℝ (Set.Ici 0) f)
    (ε : ℝ) (heps : 0 < ε) :
    ∀ᶠ n in atTop, sigmaLaw γ p (fun x => f (x/γ)) - ε ≤ ConvexLaw.active (s n) (mode n) (F n) f := by sorry

theorem one_observation
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (error : Bool) (ρ : ℝ) (hρ : 0 < ρ) (e : ℕ → ℝ)
    (hb : ∀ n, Benchmark (r n) (s n) ρ (e n)) :
    let optimal := Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0)
    (Tendsto (fun n => ConvexLaw.gapTerm error (mode n) (r n) (s n) ρ (e n) (F n)) atTop (𝓝 0) ↔ optimal) ∧
    (optimal ↔ ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |f x| ≤ K*(1+x)) →
      Tendsto (fun n => ConvexLaw.active (s n) (mode n) (F n) f) atTop
        (𝓝 (sigmaLaw γ p (fun x => f (x/γ))))) := by sorry

theorem empirical_criterion
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    :
    let optimal := Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0)
    (optimal ↔ ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, ∀ x, 0 ≤ x → |f x| ≤ K) → ∀ ε : ℝ, 0<ε →
      Tendsto (fun n => Sampling.chance (s n) (mode n)
        (Sampling.deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε)) atTop (𝓝 0)) ∧
    (optimal → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, ∀ x, 0 ≤ x → |f x| ≤ K) → ∀ ε : ℝ, 0<ε →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, Sampling.chance (s n) (mode n)
        (Sampling.deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε) ≤
          Real.exp (-c*Fintype.card (I n))) := by sorry

theorem distortion_obstruction
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (hu : ∀ n i, ((F n)ᴴ*F n) i i=1)
    (hd : Tendsto (fun n => (diagCost (rowProjection (F n)) (r n) +
      offFourth (rowProjection (F n))) / Fintype.card (I n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 ≤ δ) (ht : δ < Sampling.threshold γ p) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      Sampling.chance (s n) (mode n) (Sampling.success (F n) δ) ≤ Real.exp (-c*Fintype.card (I n)) := by sorry

theorem binary_rates {R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ (m n : ℕ), 0 < m → 0 < n → (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
      16*Real.sqrt n ≤ δ*n →
      ∃ F : Matrix (Fin m) (Fin n) ℂ,
      let γ := (m:ℝ)/n
      Binary.Circuit F (412*(1+Nat.log 2 n)*n) ∧ Binary.Circuit Fᴴ (412*(1+Nat.log 2 n)*n) ∧
      Binary.BinaryEntries m F ∧ (∀ j, (Fᴴ*F) j j = 1) ∧
      PosDef (F*Fᴴ) ∧ PosSemidef (((2:ℂ)*n/m) • 1 - F*Fᴴ) ∧
      (∃ i j : Fin n, i≠j ∧ ∀ l, F l i = F l j) ∧
      subframeLoss γ F ≤ B*(1525+16*Real.sqrt n) ∧
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark γ p ρ e →
        let D := A*(1525+16*Real.sqrt n)
        n*mmseGap p ρ e F ∈ Set.Icc 0 D ∧ n*capGap γ p ρ e F ∈ Set.Icc 0 D ∧
        ∀ k : ℕ, n*p=(k:ℝ) →
          n*|uniformErasure k ((Real.sqrt ρ:ℂ) • F) - (1-e)| ≤ D + 24*(1+R)/δ ∧
          n*|logLaw γ p e - uniformCapacity k F ρ| ≤ D + 24*(1+R)/δ := by sorry

theorem noise_amplification (hd : 0 < δ) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (F : Matrix J I ℂ)
      (γ p : ℝ) (k : ℕ), γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) →
      (Fintype.card J:ℝ) = γ*Fintype.card I → Fintype.card I*p=(k:ℝ) →
      k<Fintype.card J → PosDef (F*Fᴴ) → (∀ i, (Fᴴ*F) i i=1) → Noise.Regular F k →
      0 ≤ Noise.excess F k ∧ subframeLoss γ F ≤ K*(Fintype.card I*Noise.excess F k + 49/p) := by sorry

omit [DecidableEq κ] in
theorem duplicate_singular (F : Matrix κ ι ℂ) (h : ∃ i j, i≠j ∧ ∀ l, F l i = F l j)
    (k : ℕ) (hk : 2 ≤ k) (hn : k ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card=k ∧ (Noise.gram F S).det=0 := by sorry

theorem etf_reference {ρ : ℝ} (hr : 0 < ρ) : Benchmark (1/2) (1/2) ρ (Paley.success ρ) := by sorry

theorem flow_roots (γ p : ℝ) (hg : 0 ≤ γ ∧ γ ≤ 1) (hp : 0 ≤ p) (hq : p < 1) :
    (∀ v : ℝ, 0 ≤ v → ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ Flow.Law γ p v y) ∧
    ∃ f : ℂ → ℂ, f 0 = γ ∧ ∀ u : ℂ, ‖u‖≤1/32 →
      AnalyticAt ℂ f u ∧ ‖f u‖ ≤ 2 ∧ Flow.Law γ p u (f u) ∧
      ∀ e : ℂ, ‖e‖ ≤ 2 → Flow.Law γ p u e → e = f u := by sorry

theorem flow_estimates (R a : ℝ) (hR : 0 ≤ R) (ha : a<1) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Mat I) (γ p : ℝ) (u e : ℂ),
      Pᴴ=P → P*P=P → 0<γ → γ<1 → 0 ≤ p → Flow.Law γ p u e →
      ((p ≤ a ∧ ∃ v y : ℝ, v ∈ Set.Icc (0:ℝ) R ∧ y ∈ Set.Icc (0:ℝ) 1 ∧ u=v ∧ e=y) ∨
       (p ≤ 1/2 ∧ ‖u‖≤1/32 ∧ ‖e‖≤2)) →
      (∀ b, IsUnit (Flow.base P u b)) ∧
      E p (fun b => Flow.loss (Flow.Y P u b) e b) ≤ K * Flow.reference P γ ∧
      Flow.reference P γ ≤ K * E p (fun b => Flow.loss (Flow.Y P u b) e b) ∧
      E p (fun b => Flow.variance (Flow.Y P u b) e b) ≤
        K * (diagCost P γ + p*‖u‖^2 * Flow.reference P γ) := by sorry

theorem flow_lower (R a δ : ℝ) (hd : 0 < δ) (ha : a<1) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Mat I) (γ p v y : ℝ),
      Pᴴ=P → P*P=P → p ∈ Set.Icc δ a → v ∈ Set.Icc δ R → y ∈ Set.Icc (0:ℝ) 1 →
      Flow.Law γ p v y → Flow.reference P γ ≤ K * E p (fun b => Flow.variance (Flow.Y P v b) y b) := by sorry

theorem operator_finite [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) (he : rt (Fᴴ*F) = Fintype.card ι)
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : Operator.Midpoint f) :
    sigmaLaw γ p (fun x => f (x/γ)) ≤ ConvexLaw.active p none F f := by sorry

theorem operator_limit
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : Operator.Midpoint f)
    (ε : ℝ) (heps : 0 < ε) :
    ∀ᶠ n in atTop, sigmaLaw γ p (fun x => f (x/γ)) - ε ≤ ConvexLaw.active (s n) (mode n) (F n) f := by sorry

theorem unit_diagonal (F : Matrix κ ι ℂ) (γ : ℝ) (hg : 0 < γ) (hg' : γ ≤ 1)
    (h : PosDef (F*Fᴴ)) (hf : ∀ i, (Fᴴ*F) i i=1) :
    diagCost (rowProjection F) γ ≤ 4*deviation γ F := by sorry

omit [DecidableEq ι] in
theorem trace_estimates (F : Matrix κ ι ℂ) (γ : ℝ) (hg : 0 < γ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ*F) = Fintype.card ι) :
    deviation γ F ≤ γ*traceDefect γ F ∧
      (γ*traceDefect γ F)^2 ≤ 4*Fintype.card κ*deviation γ F := by sorry

theorem trace_equivalence
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r : ℕ → ℝ)
    (γ : ℝ) (hg : 0 < γ) (hr : ∀ n, 0 < r n)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hr' : Tendsto r atTop (𝓝 γ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n)) :
    Tendsto (fun n => deviation (r n) (F n) / Fintype.card (I n)) atTop (𝓝 0) ↔
    Tendsto (fun n => traceDefect (r n) (F n) / Fintype.card (I n)) atTop (𝓝 0) := by sorry

theorem distortion_attainment (γ p δ : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) γ)
    (hd : 0 ≤ δ) (ht : Sampling.threshold γ p < δ) :
    ∃ c : ℝ, 0<c ∧ ∀ m n k : ℕ → ℕ, (∀ i, 0 < m i) → (∀ i, m i ≤ n i) → (∀ i, k i ≤ n i) →
      Tendsto n atTop atTop → Tendsto (fun i => (m i:ℝ)/n i) atTop (𝓝 γ) →
      Tendsto (fun i => (k i:ℝ)/n i) atTop (𝓝 p) →
      ∃ F : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℂ,
        (∀ i, PosDef (F i*(F i)ᴴ) ∧ (∀ j, ((F i)ᴴ*F i) j j=1) ∧ (∀ j l, (F i j l).im=0)) ∧
        Tendsto (fun i => subframeLoss ((m i:ℝ)/n i) (F i)/n i) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, Sampling.chance ((k i:ℝ)/n i) (some (k i)) (Sampling.success (F i) δ)ᶜ
          ≤ Real.exp (-c*n i) := by sorry

theorem conjugate_gradient (F : Matrix κ ι ℂ) (K ρ : ℝ) (hk : 0 < K)
    (h : PosSemidef ((K:ℂ) • 1 - F*Fᴴ)) (hr : 0 ≤ ρ) (d : Bits ι) :
    let A := 1+(ρ:ℂ) • ConvexLaw.subgram F d
    A.PosDef ∧ (∀ x, CG.cost A x ∈ Set.Icc (CG.pair x x) ((1+ρ*K)*CG.pair x x)) ∧
    ∀ b : ι → ℂ, ∀ η : ℝ, 0<η → ∀ j : ℕ, 2*(1+ρ*K)*Real.log (1/η) ≤ j →
      CG.cost A (A⁻¹ *ᵥ b-(CG.run A b j).1) ≤ η^2 * CG.cost A (A⁻¹ *ᵥ b) := by sorry

theorem noise_finite_optimum (F G : Matrix κ ι ℂ) (k : ℕ) (ρ : ℝ)
    (hr : 0 ≤ ρ) (hk : 0 < k) (hm : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι)
    (hu : ∀ i, (Fᴴ*F) i i=1) (hf : Noise.Regular F k) (hG : rt (Gᴴ*G) = Fintype.card ι) :
    uniformCapacity k G ρ - uniformCapacity k F ρ ≤ Noise.excess F k := by sorry

theorem legendre_rates {R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ (N m d : ℕ) [Fact N.Prime], 2<N → 0<m → m≤N → d≤N →
      (m:ℝ)/(N+d) ∈ Set.Icc δ (1-δ) →
      let F := Legendre.frame N m d
      let n := (N:ℝ)+d
      let γ := (m:ℝ)/n
      let cost := 500*(1+Nat.log 2 (N+d))*(N+d)
      Binary.Circuit F cost ∧ Binary.Circuit Fᴴ cost ∧ PosSemidef (((4:ℂ)*(1+N)/m) • 1 - F*Fᴴ) ∧
      Binary.BinaryEntries m F ∧ (∀ j, (Fᴴ*F) j j = 1) ∧ PosDef (F*Fᴴ) ∧
      subframeLoss γ F ≤ B * Legendre.budget N d ∧
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark γ p ρ e →
        let D := A * Legendre.budget N d
        n*mmseGap p ρ e F ∈ Set.Icc 0 D ∧ n*capGap γ p ρ e F ∈ Set.Icc 0 D ∧
        ∀ k : ℕ, n*p=(k:ℝ) →
          n*|uniformErasure k ((Real.sqrt ρ:ℂ) • F) - (1-e)| ≤ D + 24*(1+R)/δ ∧
          n*|logLaw γ p e - uniformCapacity k F ρ| ≤ D + 24*(1+R)/δ := by sorry

end ManovaMoments
