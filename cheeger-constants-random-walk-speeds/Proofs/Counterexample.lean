module
public import Proofs.Moments
public import Proofs.FiniteProduct

@[expose] public section
noncomputable section
namespace Cheeger.Speed
open Finset Classical Filter

theorem half (f : F × F → ℕ) (l : ∀ z, len z.1 ≤ f z)
    (u : ∀ z, f z ≤ max (len z.1) (len z.2) + 1) :
    Tendsto (fun n : ℕ => mean S n (fun z => f z) / n) atTop (nhds (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨N,hN⟩ := exists_nat_gt (6 / ε^2)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have p : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have p' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : 6 < (n:ℝ) * ε^2 :=
    (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega)))
  rw [Real.dist_eq,div_sub' (by linarith : (n : ℝ) ≠ 0),abs_div,abs_of_pos p,
      div_lt_iff₀ p]
  suffices hh : |mean S n (fun z => f z) - 1/2*n|^2 < (ε*n)^2 by
    rw [mul_comm (n : ℝ) (1/2)]
    exact lt_of_not_ge (fun h => (not_le_of_gt hh) (pow_le_pow_left₀ (by positivity) h 2))
  rw [sq_abs]
  linarith [error f l u n, mul_lt_mul_of_pos_right hn' p]

theorem speed : HasSpeed S (1/2) := by
  refine half (length S) ?_ ?_
  · rintro ⟨g,h⟩
    obtain ⟨_,p,_⟩ := pathBound g h
    exact lower (p.minimal.map (MonoidHom.fst _ _) (fun _ m => (mem_product.mp m).1))
  rintro ⟨g,h⟩
  obtain ⟨_,p,c⟩ := pathBound g h
  exact p.upper.trans c

local instance (priority := high) : DecidableEq (F × Multiplicative C) := Classical.typeDecidableEq _
theorem same : HasSpeed T (1/2) := by
  unfold HasSpeed T
  simp only [mean_map quotient faithful]
  refine half (fun z => length T (quotient z)) ?_ ?_
  · rintro ⟨g,h⟩
    obtain ⟨_,p,_⟩ := pathBound g h
    have q := p.map quotient (T := T) (fun _ m => mem_image_of_mem _ m)
    have hsub : ∀ t ∈ T, (MonoidHom.fst F (Multiplicative C)) t ∈ moves := by
      intro t m
      obtain ⟨s,ms,rfl⟩ := mem_image.mp m
      exact (mem_product.mp ms).1
    exact lower (q.minimal.map (MonoidHom.fst _ _) hsub)
  rintro ⟨g,h⟩
  obtain ⟨_,p,c⟩ := pathBound g h
  exact (p.map quotient (T := T) (fun _ m => mem_image_of_mem _ m)).upper.trans c

theorem counterexample :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (A : Finset G) (q : G →* H),
      Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
      GoodMark A ∧ A.card = 20 ∧ GoodMark (A.image q) ∧ (A.image q).card = 20 ∧
      Function.Surjective q ∧ Set.InjOn q A ∧ Nonempty (q.ker ≃* FreeGroup (Fin 6)) ∧
      HasSpeed A (1/2) ∧ HasSpeed (A.image q) (1/2) := by
  let _ : Finite (Multiplicative C) := inferInstanceAs (Finite C)
  exact ⟨F × F,F × Multiplicative C,inferInstance,inferInstance,S,quotient,
    finiteProduct _ _,finiteProduct _ _,mark,size_S,goodT,(card_image_of_injOn faithful).trans size_S,
    onto,faithful,iso,speed,same⟩

end Cheeger.Speed
