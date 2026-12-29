module
public import Proofs.Error
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
variable {P : Pattern J} {j : J} {f m : Family J X}

def Bit (g : (J → X) → ℝ) := ∀ x, g x = 0 ∨ g x = 1

omit [Fintype X] [Nonempty X] in
theorem leaf_bound (b : ∀ i x, |f i x| ≤ m i x) (j : J) (x : J → X) :
    |leaf f j x| ≤ leaf m j x := by
  unfold leaf
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => b _ _)

omit [Nonempty X] in
theorem slice_bound (b : ∀ i x, |f i x| ≤ m i x) (j : J) (x : J → X) :
    |slice f j x| ≤ slice m j x := by
  unfold slice
  apply abs_le.mpr
  rw [← expect_neg_distrib]
  exact ⟨expect_le_expect fun i _ => (abs_le.mp (leaf_bound b j _)).1,
    expect_le_expect fun i _ => (abs_le.mp (leaf_bound b j _)).2⟩

theorem pick_bit (f : Family J X) (j : J) :
    ∃ g : (J → X) → ℝ, Face j g ∧ Bit g ∧
      (𝔼 x, |slice f j x|) ≤ 2 * |density (update f j g)| := by
  let g (x) : ℝ := if 0 ≤ slice f j x then 1 else 0
  let h (x) : ℝ := 1 - g x
  have a : Face j g := fun x z => by unfold g; rw [on_edge f j x z]
  have b : Face j h := fun x z => by unfold h; rw [a x z]
  have e : (𝔼 x, |slice f j x|) = density (update f j g) - density (update f j h) := by
    rw [first_mean f g a,first_mean f h b,← expect_sub_distrib]
    apply expect_congr rfl
    intro x _
    unfold h g
    split
    · next q => simp [abs_of_nonneg q]
    · next q => simp [abs_of_neg (not_le.mp q)]
  rw [e]
  rcases le_total (density (update f j g)) (-density (update f j h)) with l | l
  · exact ⟨h,b,fun x => by unfold h g; split <;> simp,by linarith [neg_le_abs (density (update f j h))]⟩
  exact ⟨g,a,fun x => by unfold g; split <;> simp,by linarith [le_abs_self (density (update f j g))]⟩

theorem lower_step (b : ∀ i x, |f i x| ≤ m i x) (t : Face j (f j))
    {g : (J → X) → ℝ} (l : (𝔼 x, |slice f j x|) ≤ 2 * |density (update f j g)|) :
    density f ^ 2 ≤ (𝔼 x, m j x) * ((𝔼 x, (m j x - 1) * (slice f j x)^2) +
      (4 * |density (update f j g)| + 4 * (𝔼 x, (slice m j x - 1)^2))) := by
  have r := first_mean f _ t
  rw [update_eq_self] at r
  rw [r]
  apply le_trans (cauchy (b j) (slice f j))
  apply mul_le_mul_of_nonneg_left _ (expect_nonneg fun x _ => (abs_nonneg _).trans (b j x))
  have p : 𝔼 x, (slice f j x)^2 ≤ 2 * (𝔼 x, |slice f j x|) +
      4 * (𝔼 x, (slice m j x - 1)^2) := by
    rw [mul_expect,mul_expect,← expect_add_distrib]
    apply expect_le_expect
    intro x _
    have a := slice_bound b j x
    rw [← sq_abs]
    rcases le_total |slice f j x| 2 with q | q
    · nlinarith [abs_nonneg (slice f j x),sq_nonneg (slice m j x - 1)]
    nlinarith
  simp only [sub_mul,one_mul,expect_sub_distrib]
  linarith
end SimplexRemoval.Box
