module

public import Matrices.BinaryConvolution
public import Matrices.BinaryMoebius

@[expose] public section


namespace Matrices
open Finset
open scoped ArithmeticFunction.Moebius
noncomputable section

def scaleSum (w : ℕ → ℝ) (f : ℝ → ℝ) (X : ℝ) :=
  ∑ a ∈ Icc 1 ⌊X⌋₊, w a * f (X/a)

theorem scaleSum_vanish (w : ℕ → ℝ) (f : ℝ → ℝ) {X : ℝ} (h : X < 1) :
    scaleSum w f X = 0 := by
  have he : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr h
  simp [scaleSum,he]

theorem scaleSum_enlarge (w : ℕ → ℝ) {f : ℝ → ℝ} (hf : ∀ X, X < 1 → f X = 0)
    {X : ℝ} {N : ℕ} (h : ⌊X⌋₊ ≤ N) :
    scaleSum w f X = ∑ a ∈ Icc 1 N, w a * f (X/a) := by
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
  intro a ha hne
  have ha' := Finset.mem_Icc.mp ha
  have hp : (0:ℝ) < a := by exact_mod_cast (show 0 < a from ha'.1)
  have he : X < a := lt_of_not_ge (fun hx => hne (Finset.mem_Icc.mpr ⟨ha'.1,Nat.le_floor hx⟩))
  rw [hf _ ((div_lt_one hp).mpr he),mul_zero]

theorem scaleSum_nested (w u : ℕ → ℝ) {f : ℝ → ℝ} (hf : ∀ X, X < 1 → f X = 0) (X : ℝ) :
    scaleSum w (scaleSum u f) X = ∑ a ∈ Icc 1 ⌊X⌋₊, ∑ b ∈ Icc 1 ⌊X⌋₊,
      w a * (u b * f (X/((a:ℝ)*b))) := by
  rcases le_or_gt 0 X with hx|hx
  · apply Finset.sum_congr rfl
    intro a ha
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [scaleSum_enlarge u hf (Nat.floor_mono (div_le_self hx ha')),Finset.mul_sum]
    simp only [div_div]
  · have he : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp [scaleSum,he]

theorem scaleSum_inversion (d : ℕ) {f : ℝ → ℝ} (hf : ∀ X, X < 1 → f X = 0) :
    scaleSum (fun a => (μ a : ℝ) * (a:ℝ)^d) (scaleSum (fun a => (a:ℝ)^d) f) = f := by
  funext X
  rw [scaleSum_nested _ _ hf]
  let g (k : ℕ) := (k:ℝ)^d * f (X/k)
  have hz (k : ℕ) (h : ⌊X⌋₊ < k) : g k = 0 := by
    have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have he : X < k := lt_of_not_ge (fun hx => h.not_ge (Nat.le_floor hx))
    simp [g,hf _ ((div_lt_one hk).mpr he)]
  refine Eq.trans ?_ ((mobius_sum_product _ g hz).trans (show g 1 = f X by simp [g]))
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [g,mul_pow,mul_assoc]

variable {n : ℕ} (w : Submodule ℚ (Fin n → ℚ) → ℝ)

theorem primitiveWeight_vanish (X : ℝ) (hx : X < 1) : primitiveWeight w X = 0 := by
  apply Finset.sum_eq_zero
  intro W h
  exact False.elim (hx.not_ge ((one_le_rationalHeight _).trans (mem_rationalPlanes.mp h)))

theorem latticeWeight_scales :
    latticeWeight w = scaleSum (fun a => (a:ℝ)^1) (scaleSum (fun a => (a:ℝ)^0) (primitiveWeight w)) := by
  funext X
  rw [scaleSum_nested _ _ (primitiveWeight_vanish w),binary_saturation_sum]
  simp

theorem primitiveWeight_mobius :
    primitiveWeight w = scaleSum (fun a => (μ a : ℝ) * (a:ℝ)^0)
      (scaleSum (fun a => (μ a : ℝ) * (a:ℝ)^1) (latticeWeight w)) := by
  rw [latticeWeight_scales,scaleSum_inversion 1 (fun _ hx => scaleSum_vanish _ _ hx),
    scaleSum_inversion 0 (primitiveWeight_vanish w)]

end
end Matrices
