module

public import AiMath.QuantumHammingConsistencyDifferentialJets
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

namespace AiMath.Quantum.Hamming
open Set
noncomputable section

def scalarSecondRemainder (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  f (x+s)-f x-s*deriv f x-s^2*deriv (deriv f) x/2

private theorem unitShift_subset {x s : ℝ} (hs : |s|≤1) :
    uIcc x (x+s) ⊆ Icc (x-1) (x+1) := by
  intro y hy
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  rcases le_total x (x+s) with hh|hh
  · rw [uIcc_of_le hh] at hy
    constructor <;> linarith [hy.1,hy.2]
  · rw [uIcc_of_ge hh] at hy
    constructor <;> linarith [hy.1,hy.2]

/-- Quantitative scalar Taylor estimate used for both lattice shifts and
the direct initial-profile time comparison. The actual ordinary derivatives
at the base point are justified separately from one-sided interval data. -/
theorem scalarSecondRemainder_bound {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s≠0) (hf : ContDiffOn ℝ 3 f (uIcc x (x+s)))
    (hFx : ContDiffAt ℝ 2 f x)
    (h3 : ∀ y ∈ uIcc x (x+s), |iteratedDeriv 3 f y|≤M) :
    |scalarSecondRemainder f x s|≤M*|s|^3/6 := by
  have hne : x≠x+s := by intro hh; apply hs; linarith
  have hFx1 : ContDiffAt ℝ 1 f x := hFx.of_le (by norm_num)
  have hu := uniqueDiffOn_uIcc hne
  have hx : x∈uIcc x (x+s) := left_mem_uIcc
  have h1 : iteratedDerivWithin 1 f (uIcc x (x+s)) x=deriv f x := by
    simpa only [iteratedDeriv_one] using
      iteratedDerivWithin_eq_iteratedDeriv hu hFx1 hx
  have h2 : iteratedDerivWithin 2 f (uIcc x (x+s)) x=deriv (deriv f) x := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      iteratedDerivWithin_eq_iteratedDeriv hu hFx hx
  have hTaylor : taylorWithinEval f 2 (uIcc x (x+s)) x (x+s)=
      f x+s*deriv f x+s^2*deriv (deriv f) x/2 := by
    norm_num [taylorWithinEval_succ,taylor_within_zero_eval,h1,h2,smul_eq_mul] <;> ring
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hne hf
  rw [hTaylor] at he
  have hrem : scalarSecondRemainder f x s=iteratedDeriv 3 f y*s^3/6 := by
    dsimp [scalarSecondRemainder]
    norm_num at he
    linarith only [he]
  have hM := h3 y (Ioo_subset_Icc_self hy)
  rw [hrem,abs_div,abs_mul,abs_pow,show |(6:ℝ)|=6 by norm_num]
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM (pow_nonneg (abs_nonneg s) 3)) (by norm_num : (0:ℝ)≤6)
  exact hh

private theorem scalar_unit_remainder_bound {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s=(-1:ℝ) ∨ s=1)
    (hf : ContDiffOn ℝ 3 f (Icc (x-1) (x+1)))
    (h3 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 3 f y|≤M) :
    |scalarSecondRemainder f x s|≤M/6 := by
  have hsAbs : |s|≤1 := by rcases hs with rfl|rfl <;> norm_num
  have hneq : s≠0 := by rcases hs with rfl|rfl <;> norm_num
  have hsub := unitShift_subset (x:=x) hsAbs
  have hF := hf.mono hsub
  have hFx : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (Icc_mem_nhds_iff.2 ⟨by linarith,by linarith⟩)).of_le (by norm_num)
  have hh := scalarSecondRemainder_bound hneq hF hFx (fun y hy => h3 y (hsub hy))
  rcases hs with rfl|rfl <;> simpa using hh

/-- Actual one-step spatial remainder of the carrier-removed stencil. -/
def spatialSecondRemainder (n b : ℝ) (up down : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  radialStride n b 1 (fun y => (up y,down y)) x-
    coinAt n b x (up x,down x)-differentialFirst n b up down x-
    differentialSecond n b up down x

theorem spatialSecondRemainder_identity (n b x : ℝ) (up down : ℝ → ℝ) :
    spatialSecondRemainder n b up down x=
      (scalarSecondRemainder (fun y => beta n b y*up y) x (-1)+
        scalarSecondRemainder (mu n b) x (-1)*down x,
       -beta n b x*scalarSecondRemainder down x 1) := by
  have hx : x+(-1)=x-1 := by ring
  apply Prod.ext
  · dsimp [spatialSecondRemainder,radialStride,coinAt,differentialFirst,differentialSecond,
      scalarSecondRemainder]
    rw [hx]
    ring
  · dsimp [spatialSecondRemainder,radialStride,coinAt,differentialFirst,differentialSecond,
      scalarSecondRemainder]
    ring

/-- A quantitative third-order remainder estimate for arbitrary actual
component functions. The inputs are bounds on the concrete third
derivatives of beta*up, mu and down on the full Taylor interval; no spatial
remainder or desired two-step error bound is supplied as a hypothesis.
Uniform packet/scaling bounds and the finite physical join remain separate. -/
theorem spatialSecondRemainder_l1_bound {n b x MU MM MD : ℝ} (hb : |b|<n-2*x)
    {up down : ℝ → ℝ}
    (hU : ContDiffOn ℝ 3 (fun y => beta n b y*up y) (Icc (x-1) (x+1)))
    (hM : ContDiffOn ℝ 3 (mu n b) (Icc (x-1) (x+1)))
    (hD : ContDiffOn ℝ 3 down (Icc (x-1) (x+1)))
    (hU3 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 3 (fun z => beta n b z*up z) y|≤MU)
    (hM3 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 3 (mu n b) y|≤MM)
    (hD3 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 3 down y|≤MD) :
    |(spatialSecondRemainder n b up down x).1|+|(spatialSecondRemainder n b up down x).2|≤
      (MU+|down x| *MM+beta n b x*MD)/6 := by
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have h1 := scalar_unit_remainder_bound (Or.inl rfl) hU hU3
  have h2 := scalar_unit_remainder_bound (Or.inl rfl) hM hM3
  have h3 := scalar_unit_remainder_bound (Or.inr rfl) hD hD3
  rw [spatialSecondRemainder_identity]
  try dsimp only [Prod.fst,Prod.snd]
  calc
    _ ≤ |scalarSecondRemainder (fun y => beta n b y*up y) x (-1)|+
        |scalarSecondRemainder (mu n b) x (-1)| *|down x|+
        beta n b x*|scalarSecondRemainder down x 1| := by
      have hh := abs_add_le (scalarSecondRemainder (fun y => beta n b y*up y) x (-1))
        (scalarSecondRemainder (mu n b) x (-1)*down x)
      simp only [abs_mul,abs_neg,abs_of_pos hB] at hh ⊢
      linarith
    _ ≤ MU/6+(MM/6)*|down x|+beta n b x*(MD/6) :=
      add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left h3 hB.le)
    _ = _ := by ring

#print axioms spatialSecondRemainder_identity
#print axioms spatialSecondRemainder_l1_bound

end
end AiMath.Quantum.Hamming
