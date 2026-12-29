module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section
noncomputable section
namespace ManovaMoments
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
    (∀ (F : Matrix (Fin m) (Fin n) ℂ), PosDef (F*Fᴴ) → (∀ i, (Fᴴ*F) i i = 1) →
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

end ManovaMoments
