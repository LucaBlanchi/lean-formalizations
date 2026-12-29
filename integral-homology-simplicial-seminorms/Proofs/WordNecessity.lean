module

public import Proofs.WordFinite
public import Proofs.WordPresentation
public import Proofs.DualCost

@[expose] public section

namespace ZeroSeminorm.Words

open Digits Bar

theorem vanishes_one {G : Type} [Group G] (x : C G 1) : cost x = 0 := by
  obtain ⟨f,_,h⟩ := Cut.witness x
  let L : Chains ℤ G 1 →ₗ[ℤ] ℝ := (f.val.toLinearMap.toAddMonoidHom.comp realMap).toIntLinearMap
  have B (a : G) : L (edge a) = f.val (gen ![1,a]) := by
    change f.val (real (simplex ℤ ![1,a])) = _
    rw [simplex,real_single]
    rfl
  have H (a b : G) : L (edge (a*b)) = L (edge a) + L (edge b) := by
    apply one_primitive
    intro t u
    change f.val (real _) = 0
    rw [border_real]
    exact f.property _
  have E (a : G) : L (edge a) = 0 := by
    have P (d : ℕ) : L (edge (a^d)) = (d:ℝ) * L (edge a) := by
      induction d with
      | zero => simpa using (H 1 1).symm
      | succ d ih =>
        rw [pow_succ,H,ih,Nat.cast_succ];ring
    by_contra hn
    obtain ⟨d,hd⟩ := exists_nat_gt (‖f.val‖ / ‖L (edge a)‖)
    have h' := (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hd
    have h₀ : ‖L (edge (a^d))‖ ≤ ‖f.val‖ := by rw [B];exact gen_bound _ _
    rw [P,norm_mul,Real.norm_of_nonneg (by positivity)] at h₀
    exact h'.not_ge h₀
  have Z : f.val = 0 := by
    apply Chain.ext
    intro t
    have he := E (t 0)
    rw [edge_single] at he
    change f.val (real (Finsupp.single t 1)) = 0 at he
    rw [real_single] at he
    exact he
  rw [Z] at h
  exact le_antisymm h (le_cost _ _ (fun _ => norm_nonneg _))

/-- Theorem B, necessity, in the integral coinvariant bar model. A single
positive certificate relation for all degrees, including the strict upper
Dedekind cuts for real *quotient* cost. -/
theorem necessary (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    (Homology G 0).FG ∧ (Homology G 1).FG ∧ (∀ x : C G 1, cost x = 0) ∧
    ∃ A : Names G,
      CE (fun a : Data => lower G ℤ a.1 (value A (a.1+1) a.2) = 0) ∧
      CE (fun a : Data => ∃ y, lower G ℤ a.1 y = value A a.1 a.2) ∧
      CE (fun q : Query => cost (real (value A q.1.1 q.1.2)) < (q.2.1:ℝ)/(q.2.2+1:ℝ)) ∧
      ∀ n : ℕ, Function.Surjective (value A n) := by
  have : Group.FG G := FiniteControl.fp_fg
  obtain ⟨A⟩ := effective_fp G
  exact ⟨finite_one G,finite_two G,vanishes_one,A,necessity A⟩

end ZeroSeminorm.Words
