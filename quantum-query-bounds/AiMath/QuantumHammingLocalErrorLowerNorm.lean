module

public import AiMath.QuantumHammingLocalErrorTaylor

@[expose] public section

namespace AiMath.Quantum.Hamming
open Set
noncomputable section

private theorem unit_subset {x s : ℝ} (hs : |s| ≤ 1) :
    uIcc x (x+s) ⊆ Icc (x-1) (x+1) := by
  intro y hy
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  rcases le_total x (x+s) with hh|hh
  · rw [uIcc_of_le hh] at hy
    constructor <;> linarith [hy.1,hy.2]
  · rw [uIcc_of_ge hh] at hy
    constructor <;> linarith [hy.1,hy.2]

private theorem first_unit_bound {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s=(-1:ℝ) ∨ s=1)
    (hf : ContDiffOn ℝ 2 f (Icc (x-1) (x+1)))
    (h2 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 2 f y| ≤ M) :
    |scalarFirstRemainder f x s| ≤ M/2 := by
  have hsAbs : |s| ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  have hneq : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsub := unit_subset (x:=x) hsAbs
  have hFx : ContDiffAt ℝ 1 f x :=
    (hf.contDiffAt (Icc_mem_nhds_iff.2 ⟨by linarith,by linarith⟩)).of_le (by norm_num)
  have hh := scalarFirstRemainder_bound hneq (hf.mono hsub) hFx (fun y hy => h2 y (hsub hy))
  rcases hs with rfl|rfl <;> simpa using hh

private theorem zero_unit_bound {f : ℝ → ℝ} {x s M : ℝ}
    (hs : s=(-1:ℝ) ∨ s=1)
    (hf : ContDiffOn ℝ 1 f (Icc (x-1) (x+1)))
    (h1 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 1 f y| ≤ M) :
    |scalarZeroRemainder f x s| ≤ M := by
  have hsAbs : |s| ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  have hneq : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsub := unit_subset (x:=x) hsAbs
  have hh := scalarZeroRemainder_bound hneq (hf.mono hsub) (fun y hy => h1 y (hsub hy))
  rcases hs with rfl|rfl <;> simpa using hh

/-- The order-one finite-stencil remainder has a literal norm bound from
its actual second derivatives. This is used on the actual field D1u. -/
theorem spatialFirstRemainder_l1_bound {n b x MU MM MD : ℝ} (hb : |b| < n-2*x)
    {up down : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 (fun y => beta n b y*up y) (Icc (x-1) (x+1)))
    (hM : ContDiffOn ℝ 2 (mu n b) (Icc (x-1) (x+1)))
    (hD : ContDiffOn ℝ 2 down (Icc (x-1) (x+1)))
    (hU2 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 2 (fun z => beta n b z*up z) y| ≤ MU)
    (hM2 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 2 (mu n b) y| ≤ MM)
    (hD2 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 2 down y| ≤ MD) :
    |(spatialFirstRemainder n b up down x).1|+|(spatialFirstRemainder n b up down x).2| ≤
      (MU+|down x| *MM+beta n b x*MD)/2 := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hRu := first_unit_bound (Or.inl rfl) hU hU2
  have hRm := first_unit_bound (Or.inl rfl) hM hM2
  have hRd := first_unit_bound (Or.inr rfl) hD hD2
  rw [spatialFirstRemainder_identity]
  calc
    _ ≤ |scalarFirstRemainder (fun y => beta n b y*up y) x (-1)|+
        |scalarFirstRemainder (mu n b) x (-1)| *|down x|+
        beta n b x*|scalarFirstRemainder down x 1| := by
      have ht := abs_add_le (scalarFirstRemainder (fun y => beta n b y*up y) x (-1))
        (scalarFirstRemainder (mu n b) x (-1)*down x)
      simp only [abs_mul,abs_neg,abs_of_pos hB] at ht ⊢
      linarith only [ht]
    _ ≤ MU/2+(MM/2)*|down x|+beta n b x*(MD/2) := by gcongr
    _ = _ := by ring

/-- The order-zero finite-stencil remainder, used on the actual field D2u,
requires only first derivatives of those fields. -/
theorem spatialZeroRemainder_l1_bound {n b x MU MM MD : ℝ} (hb : |b| < n-2*x)
    {up down : ℝ → ℝ}
    (hU : ContDiffOn ℝ 1 (fun y => beta n b y*up y) (Icc (x-1) (x+1)))
    (hM : ContDiffOn ℝ 1 (mu n b) (Icc (x-1) (x+1)))
    (hD : ContDiffOn ℝ 1 down (Icc (x-1) (x+1)))
    (hU1 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 1 (fun z => beta n b z*up z) y| ≤ MU)
    (hM1 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 1 (mu n b) y| ≤ MM)
    (hD1 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 1 down y| ≤ MD) :
    |(spatialZeroRemainder n b up down x).1|+|(spatialZeroRemainder n b up down x).2| ≤
      MU+|down x| *MM+beta n b x*MD := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hRu := zero_unit_bound (Or.inl rfl) hU hU1
  have hRm := zero_unit_bound (Or.inl rfl) hM hM1
  have hRd := zero_unit_bound (Or.inr rfl) hD hD1
  rw [spatialZeroRemainder_identity]
  calc
    _ ≤ |scalarZeroRemainder (fun y => beta n b y*up y) x (-1)|+
        |scalarZeroRemainder (mu n b) x (-1)| *|down x|+
        beta n b x*|scalarZeroRemainder down x 1| := by
      have ht := abs_add_le (scalarZeroRemainder (fun y => beta n b y*up y) x (-1))
        (scalarZeroRemainder (mu n b) x (-1)*down x)
      simp only [abs_mul,abs_neg,abs_of_pos hB] at ht ⊢
      linarith only [ht]
    _ ≤ MU+MM*|down x|+beta n b x*MD := by gcongr
    _ = _ := by ring

#print axioms spatialFirstRemainder_l1_bound
#print axioms spatialZeroRemainder_l1_bound
end
end AiMath.Quantum.Hamming
