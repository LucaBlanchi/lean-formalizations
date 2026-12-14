module

public import AiMath.QuantumHammingConsistencyTaylor

@[expose] public section

namespace AiMath.Quantum.Hamming
open Set
noncomputable section

def scalarFirstRemainder (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  f (x+s)-f x-s*deriv f x

def scalarZeroRemainder (f : ℝ → ℝ) (x s : ℝ) : ℝ := f (x+s)-f x

theorem scalarFirstRemainder_bound {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s ≠ 0) (hf : ContDiffOn ℝ 2 f (uIcc x (x+s)))
    (hFx : ContDiffAt ℝ 1 f x)
    (h2 : ∀ y ∈ uIcc x (x+s), |iteratedDeriv 2 f y| ≤ M) :
    |scalarFirstRemainder f x s| ≤ M*|s|^2/2 := by
  have hne : x ≠ x+s := by intro hh; apply hs; linarith
  have hu := uniqueDiffOn_uIcc hne
  have h1 : iteratedDerivWithin 1 f (uIcc x (x+s)) x=deriv f x := by
    simpa only [iteratedDeriv_one] using
      iteratedDerivWithin_eq_iteratedDeriv hu hFx left_mem_uIcc
  have hTaylor : taylorWithinEval f 1 (uIcc x (x+s)) x (x+s)=f x+s*deriv f x := by
    norm_num [taylorWithinEval_succ,taylor_within_zero_eval,h1,smul_eq_mul] <;> ring
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) hne hf
  rw [hTaylor] at he
  have hrem : scalarFirstRemainder f x s=iteratedDeriv 2 f y*s^2/2 := by
    dsimp [scalarFirstRemainder]
    norm_num at he
    linarith only [he]
  have hM := h2 y (Ioo_subset_Icc_self hy)
  rw [hrem,abs_div,abs_mul,abs_pow,show |(2:ℝ)|=2 by norm_num]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM (pow_nonneg (abs_nonneg s) 2)) (by norm_num)

theorem scalarZeroRemainder_bound {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s ≠ 0) (hf : ContDiffOn ℝ 1 f (uIcc x (x+s)))
    (h1 : ∀ y ∈ uIcc x (x+s), |iteratedDeriv 1 f y| ≤ M) :
    |scalarZeroRemainder f x s| ≤ M*|s| := by
  have hne : x ≠ x+s := by intro hh; apply hs; linarith
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=0) hne hf
  have hrem : scalarZeroRemainder f x s=iteratedDeriv 1 f y*s := by
    dsimp [scalarZeroRemainder]
    norm_num [taylor_within_zero_eval] at he
    rw [iteratedDeriv_one]
    linarith only [he]
  rw [hrem,abs_mul]
  exact mul_le_mul_of_nonneg_right (h1 y (Ioo_subset_Icc_self hy)) (abs_nonneg s)

private theorem unitShift_subset {x s : ℝ} (hs : |s| ≤ 1) :
    uIcc x (x+s) ⊆ Icc (x-1) (x+1) := by
  intro y hy
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  rcases le_total x (x+s) with hh|hh
  · rw [uIcc_of_le hh] at hy
    constructor <;> linarith [hy.1,hy.2]
  · rw [uIcc_of_ge hh] at hy
    constructor <;> linarith [hy.1,hy.2]

private theorem scalar_first_unit {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s=(-1:ℝ) ∨ s=1)
    (hf : ContDiffOn ℝ 2 f (Icc (x-1) (x+1)))
    (h2 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 2 f y| ≤ M) :
    |scalarFirstRemainder f x s| ≤ M/2 := by
  have hsAbs : |s| ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  have hneq : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsub := unitShift_subset (x:=x) hsAbs
  have hFx : ContDiffAt ℝ 1 f x :=
    (hf.contDiffAt (Icc_mem_nhds_iff.2 ⟨by linarith,by linarith⟩)).of_le (by norm_num)
  have hh := scalarFirstRemainder_bound hneq (hf.mono hsub) hFx
    (fun y hy => h2 y (hsub hy))
  rcases hs with rfl|rfl <;> simpa using hh

private theorem scalar_zero_unit {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s=(-1:ℝ) ∨ s=1)
    (hf : ContDiffOn ℝ 1 f (Icc (x-1) (x+1)))
    (h1 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 1 f y| ≤ M) :
    |scalarZeroRemainder f x s| ≤ M := by
  have hsAbs : |s| ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  have hneq : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsub := unitShift_subset (x:=x) hsAbs
  have hh := scalarZeroRemainder_bound hneq (hf.mono hsub) (fun y hy => h1 y (hsub hy))
  rcases hs with rfl|rfl <;> simpa using hh

def spatialFirstRemainder (n b : ℝ) (up down : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  radialStride n b 1 (fun y => (up y,down y)) x-
    coinAt n b x (up x,down x)-differentialFirst n b up down x

def spatialZeroRemainder (n b : ℝ) (up down : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  radialStride n b 1 (fun y => (up y,down y)) x-coinAt n b x (up x,down x)

theorem spatialFirstRemainder_identity (n b x : ℝ) (up down : ℝ → ℝ) :
    spatialFirstRemainder n b up down x=
      (scalarFirstRemainder (fun y => beta n b y*up y) x (-1)+
        scalarFirstRemainder (mu n b) x (-1)*down x,
       -beta n b x*scalarFirstRemainder down x 1) := by
  have hx : x+(-1)=x-1 := by ring
  ext <;> dsimp [spatialFirstRemainder,radialStride,coinAt,differentialFirst,scalarFirstRemainder]
  · rw [hx]
    ring
  · ring

theorem spatialZeroRemainder_identity (n b x : ℝ) (up down : ℝ → ℝ) :
    spatialZeroRemainder n b up down x=
      (scalarZeroRemainder (fun y => beta n b y*up y) x (-1)+
        scalarZeroRemainder (mu n b) x (-1)*down x,
       -beta n b x*scalarZeroRemainder down x 1) := by
  have hx : x+(-1)=x-1 := by ring
  ext <;> dsimp [spatialZeroRemainder,radialStride,coinAt,scalarZeroRemainder]
  · rw [hx]
    ring
  · ring

#print axioms scalarFirstRemainder_bound
#print axioms scalarZeroRemainder_bound
#print axioms spatialFirstRemainder_identity
#print axioms spatialZeroRemainder_identity
end
end AiMath.Quantum.Hamming
