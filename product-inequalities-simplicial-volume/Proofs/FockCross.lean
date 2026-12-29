module

public import Proofs.FockPull

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain
noncomputable section

universe u
/-- Series k X a v records a product of k two-classes, including the product
v of their individual seminorms. -/
inductive Series : (k : ℕ) → (X : Type u) → [TopologicalSpace X] → Hom X (2*k) → ℝ → Prop
  | start {X : Type u} [TopologicalSpace X] (a : Hom X 2) : Series 1 X a ‖a‖
  | step {k : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (a : Hom X 2) (b : Hom Y (2*k)) {v : ℝ} (h : Series k Y b v) :
      Series (k+1) (X × Y) (compTimes (by omega) (by omega) a b) (‖a‖ * v)

variable {X : Type u} [TopologicalSpace X] {k : ℕ} {a : Hom X (2*k)} {v : ℝ}

theorem Series.detect (s : Series k X a v) :
    ∃ f : ℕ → Co (singular X) 3, (∀ i < k, Closed (f i)) ∧ (∀ i < k, BoundedBy (f i) 1) ∧
      cups f k (represent a) = v := by
  induction s with
  | @start X _ a =>
    obtain ⟨f,hf,bf,e⟩ := norming (represent a)
    refine ⟨fun _ => f,fun _ _ => hf,fun _ _ => bf,?_⟩
    rw [cups,cups,prepend_aug,e,volume_repr]
  | @step k X Y _ _ a b v h ih =>
    obtain ⟨g,hg,bg,eg⟩ := ih
    obtain ⟨f,hf,bf,ef⟩ := norming (represent a)
    let w : ℕ → Co (singular (X × Y)) 3 := fun i =>
      if i=k then pull ContinuousMap.fst (alternating f) else pull ContinuousMap.snd (g i)
    refine ⟨w,?_,?_,?_⟩
    · intro i hi
      unfold w;split
      · exact pull_closed _ (alt_closed _ hf)
      · exact pull_closed _ (hg i (by omega))
    · intro i hi
      unfold w;split
      · exact pull_bound _ (alt_bound _ bf)
      · exact pull_bound _ (bg i (by omega))
    · have C : cups w k = pull ContinuousMap.snd (cups g k) := by
        rw [← pull_cups];apply cups_congr
        intro i hi;simp [w,hi.ne]
      rw [cups,C,show w k = pull ContinuousMap.fst (alternating f) by simp [w]]
      unfold prepend
      erw [eval_comp _ _ _ _ f _ hf (cups_closed hg),eg,ef,volume_repr]

theorem Series.positive (s : Series k X a v) : 0 < k := by
  cases s <;> omega

theorem squarePositive (k : ℕ) (h : 0 < k) : 0 < squareConstant k := by
  have H : (1:ℝ) ≤ k := by exact_mod_cast h
  have X : 0 < (2*k-1:ℝ) := by linarith
  have P : 0 < oddProd k := prod_pos fun i _ => by positivity
  unfold squareConstant;positivity

theorem Series.lower (s : Series k X a v) :
    v ≤ √(squareConstant k) * ‖a‖ := by
  obtain ⟨f,h,b,e⟩ := s.detect
  have B (i : ℕ) (hi : i < k) : bounded (f i) := ⟨1,by norm_num,b i hi⟩
  have eq := folded_eq h B (fun _ _ => sameClass.refl _) B
  obtain ⟨w,_,hw⟩ := eq
  have ev := hw (represent a)
  rw [represent_cycle,map_zero,sub_eq_zero,e] at ev
  have S := dual_estimate (represent a) _ (folded_closed h)
    (Real.sqrt_pos.mpr (squarePositive _ s.positive))
    (fun z => Real.le_sqrt_of_sq_le (by rw [sq_abs];exact folded_bound h b z))
  rw [ev,volume_repr] at S
  exact (le_abs_self _).trans S

end
end ProductVolume.Singular
