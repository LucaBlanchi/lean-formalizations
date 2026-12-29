module
public import Proofs.Cylinder
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]
omit [Fintype J] [DecidableEq J] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

def Simple (S : Finset J) (g : Space J X → ℝ) :=
  Continuous g ∧ (∀ x, |g x| ≤ 1) ∧ ∀ n, Away S (fun x => g (point n x))

theorem dyadic (k : ℕ) {h : Space J X → ℝ} (e : Measurable[fieldOf X S] h)
    (b : ∀ᵐ x ∂μ, |h x| ≤ 1) (t : Integrable h μ) :
    ∃ g, Simple S g ∧ (∫ x, |h x - g x| ∂μ) ≤ (3/4:ℝ)^k := by
  induction k generalizing h with
  | zero =>
    refine ⟨fun _ => 0,⟨continuous_const,fun _ => by simp,fun _ _ _ _ => rfl⟩,?_⟩
    simpa using integral_mono_ae t.abs (integrable_const _) b
  | succ k ih =>
    let A := {x | 0 ≤ h x}
    have r : MeasurableSet[fieldOf X S] A := measurableSet_le measurable_const e
    have d := bound X S _ r
    let y (x) := 2*h x + 1 - 2*hit A x
    have hy : Measurable[fieldOf X S] y :=
      ((e.const_mul 2).add_const 1).sub ((measurable_const.indicator r).const_mul 2)
    have iy : Integrable y μ := ((t.const_mul _).add (integrable_const _)).sub
      ((hit_int d).const_mul _)
    have byy : ∀ᵐ x ∂μ, |y x| ≤ 1 := by
      filter_upwards [b] with x hx
      rw [abs_le] at hx ⊢
      by_cases q : 0 ≤ h x <;> simp only [y,hit,A,indicator,mem_ofPred] <;> split <;>
        constructor <;> linarith
    obtain ⟨v,⟨cv,bv,av⟩,l⟩ := ih hy byy iy
    obtain ⟨D,m,md⟩ := approx_set μ r (by positivity : 0 < (3/4:ℝ)^k/4)
    let g (x) := (v x + 2*hit D x - 1)/2
    have ch : Continuous (hit D) := m.1.continuous_indicator continuous_const
    have cg : Continuous g := by unfold g; fun_prop
    refine ⟨g,⟨cg,?_,?_⟩,?_⟩
    · intro x
      have l := abs_le.mp (bv x)
      rw [abs_le]
      unfold g
      constructor <;> linarith [show 0 ≤ hit D x from hit_nonneg D x,hit_bound D x]
    · intro n x z s
      dsimp only [g]
      rw [show v (point n x) = v (point n z) from av n x z s]
      by_cases r : point n x ∈ D
      · simp [hit,r,(m.2 n x z s).mp r]
      simp [hit,r,mt (m.2 n x z s).mpr r]
    have w : MeasurableSet (D ∆ A) := m.1.1.measurableSet.symmDiff d
    have p (x) : |h x - g x| ≤ (1/2)*|y x - v x| + hit (D ∆ A) x := by
      have a : h x - g x = (1/2)*(y x - v x) + (hit A x - hit D x) := by
        unfold g y; ring
      rw [a]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      apply add_le_add le_rfl
      by_cases ha : x ∈ A <;> by_cases hd : x ∈ D <;> norm_num [hit,mem_symmDiff,ha,hd]
    have wv := (iy.sub (cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).abs
    have ig : Integrable g μ := cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply (integral_mono (t.sub ig).abs ((wv.const_mul _).add (hit_int w)) p).trans
    simp only [Pi.add_apply]
    rw [integral_add (wv.const_mul _) (hit_int w),integral_const_mul,
      show (∫ x, hit (D ∆ A) x ∂μ) = μ.real (D ∆ A) from integral_indicator_one w,pow_succ]
    simp only [Pi.sub_apply]; linarith
end SimplexRemoval.Stone
