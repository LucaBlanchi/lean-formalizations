module

public import AiMath.QuantumHammingInitialProfile
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def initialProfileGenerator (n b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -beta n b x*deriv f x-deriv (beta n b) x/2*f x

theorem hasDerivAt_initialProfile {n b y : ℝ} {f : ℝ → ℝ}
    (hy : 0<y) (hf : DifferentiableAt ℝ f (initialCoordinate n b y)) :
    HasDerivAt (initialProfile n b f)
      (initialProfile n b (initialProfileGenerator n b f) y) y := by
  let x := initialCoordinate n b y
  have hb : |b|<n-2*x := initialCoordinate_interior hy
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hp := beta_pos hr hb
  have hs := Real.sqrt_pos.2 hp
  have hB : HasDerivAt (beta n b) (deriv (beta n b) x) x :=
    (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hx := hasDerivAt_initialCoordinate (n:=n) (b:=b) hy
  have hcomp : HasDerivAt (fun z => beta n b (initialCoordinate n b z))
      (deriv (beta n b) x * (-beta n b x)) y :=
    HasDerivAt.comp (h₂:=beta n b) (h:=initialCoordinate n b) y hB hx
  have hroot := hcomp.sqrt (by change beta n b x≠0; exact hp.ne')
  have hh := hroot.mul (hf.hasDerivAt.comp y hx)
  have h := hh.congr_of_eventuallyEq (initialProfile_eventuallyEq hy)
  convert h using 1
  simp only [initialProfile,if_pos hy,initialProfileGenerator]
  have hsq := Real.sq_sqrt hp.le
  change Real.sqrt (beta n b x)*
    (-beta n b x*deriv f x-deriv (beta n b) x/2*f x)=_
  dsimp only [Pi.mul_apply,Function.comp_apply]
  generalize Real.sqrt (beta n b x)=r at *
  rw [←hsq]
  field_simp [hs.ne']
  ring

theorem contDiffAt_initialProfileGenerator {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (initialProfileGenerator n b f) x := by
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hB : ContDiffAt ℝ ∞ (beta n b) x :=
    (contDiffAt_beta hr hb).of_le le_top
  have hB' : ContDiffAt ℝ ∞ (deriv (beta n b)) x :=
    hB.derivWithin (by simp)
  have hf' : ContDiffAt ℝ ∞ (deriv f) x := hf.derivWithin (by simp)
  exact (hB.neg.mul hf').sub ((hB'.div_const 2).mul hf)

def initialProfileJet (n b : ℝ) (f : ℝ → ℝ) : ℕ → (ℝ → ℝ)
  | 0 => f
  | m+1 => initialProfileGenerator n b (initialProfileJet n b f m)

theorem contDiffAt_initialProfileJet {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ContDiffAt ℝ ∞ (initialProfileJet n b f m) x := by
  induction m with
  | zero => exact hf
  | succ m ih => exact contDiffAt_initialProfileGenerator hb ih

/-- Exact positive-coordinate jets, expressed using the actual radial
generator. The subsequent estimates apply these to the concrete packet. -/
theorem iteratedDeriv_initialProfile {n b y : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) (hy : 0<y) :
    iteratedDeriv m (initialProfile n b f) y=
      initialProfile n b (initialProfileJet n b f m) y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (initialProfile n b f) =ᶠ[𝓝 y]
        initialProfile n b (initialProfileJet n b f m) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      exact ih hz
    rw [heq.deriv_eq]
    have hjet := contDiffAt_initialProfileJet
      (initialCoordinate_interior (n:=n) (b:=b) hy) hf.contDiffAt m
    exact (hasDerivAt_initialProfile hy (hjet.differentiableAt (by simp))).deriv

#print axioms hasDerivAt_initialProfile
#print axioms contDiffAt_initialProfileGenerator
#print axioms iteratedDeriv_initialProfile
end
end AiMath.Quantum.Hamming
