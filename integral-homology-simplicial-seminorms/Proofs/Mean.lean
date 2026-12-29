module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace ZeroSeminorm

noncomputable section

open Filter Topology

/-- Only the values on bounded sequences matter. -/
structure Mean where
  avg : (ℤ → ℝ) →ₗ[ℝ] ℝ
  const : ∀ a : ℝ, avg (fun _ => a) = a
  contract : ∀ (u : ℤ → ℝ) (M : ℝ), (∀ j, ‖u j‖ ≤ M) → ‖avg u‖ ≤ M
  invariant : ∀ (u : ℤ → ℝ) (M : ℝ), (∀ j, ‖u j‖ ≤ M) →
    ∀ k : ℤ, avg (fun j => u (j-k)) = avg u

theorem limit_extension (U : Ultrafilter ℕ) :
    ∃ ℒ : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ (f : ℕ → ℝ) (x : ℝ), Tendsto f U (𝓝 x) → ℒ f = x := by
  let V : Submodule ℝ (ℕ → ℝ) := {
    carrier := {u | ∃ x : ℝ, Tendsto u U (𝓝 x)}
    zero_mem' := ⟨0,tendsto_const_nhds⟩
    add_mem' := by rintro u v ⟨x,hx⟩ ⟨y,hy⟩; exact ⟨x+y,hx.add hy⟩
    smul_mem' := by rintro c u ⟨x,hx⟩; exact ⟨c • x,hx.const_smul c⟩
  }
  choose p hp using fun u : V => (show ∃ x : ℝ, Tendsto u.val U (𝓝 x) from u.property)
  let L : V →ₗ[ℝ] ℝ := {
    toFun := p
    map_add' := fun x y => tendsto_nhds_unique (hp (x+y)) ((hp x).add (hp y))
    map_smul' := fun c x => tendsto_nhds_unique (hp (c • x)) ((hp x).const_smul c)
  }
  obtain ⟨g,hg⟩ := L.exists_extend
  refine ⟨g,fun f x h => ?_⟩
  let u : V := ⟨f,x,h⟩
  exact (LinearMap.congr_fun hg u).trans (tendsto_nhds_unique (hp u) h)

def cesaro : (ℤ → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun := fun u n => (∑ j ∈ Finset.range (n+1), u (j:ℤ)) / ((n:ℝ)+1)
  map_add' := by intros; ext; simp [Finset.sum_add_distrib,add_div]
  map_smul' := by intros; ext; simp [← Finset.mul_sum,mul_div_assoc]

theorem cesaro_bound (u : ℤ → ℝ) (M : ℝ) (hu : ∀ j, ‖u j‖ ≤ M) (n : ℕ) :
    ‖cesaro u n‖ ≤ M := by
  change ‖(∑ j ∈ Finset.range (n+1), u (j:ℤ)) / ((n:ℝ)+1)‖ ≤ _
  rw [norm_div,Real.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity),
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun (j : ℕ) _ => hu j)).trans ?_)
  simp [mul_comm]

theorem mean_exists : Nonempty Mean := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ℒ,hℒ⟩ := limit_extension U
  let m := ℒ.comp cesaro
  have hc (a : ℝ) : m (fun _ => a) = a := by
    apply hℒ
    refine tendsto_const_nhds.congr (fun n => ?_)
    change a = (∑ _j ∈ Finset.range (n+1), a) / ((n:ℝ)+1)
    rw [eq_div_iff (by positivity)]
    simp [mul_comm]
  have hb (u : ℤ → ℝ) (M : ℝ) (hu : ∀ j, ‖u j‖ ≤ M) : ‖m u‖ ≤ M := by
    have hh : Metric.closedBall 0 M ∈ U.map (cesaro u) := by
      change ∀ᶠ n in (U : Filter ℕ), cesaro u n ∈ Metric.closedBall 0 M
      exact Filter.Eventually.of_forall (fun n => Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact cesaro_bound u M hu n))
    obtain ⟨x,hx,he⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall _ _) _ hh
    rw [Ultrafilter.coe_map] at he
    change ‖ℒ (cesaro u)‖ ≤ _
    rw [hℒ _ _ he]
    simpa [Metric.mem_closedBall] using hx
  have step (u : ℤ → ℝ) (M : ℝ) (hu : ∀ j, ‖u j‖ ≤ M) :
      m (fun j => u (j+1)) = m u := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hℒ
    apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
    have hn : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds (x := M+M)).div_atTop hn)
    change ‖(∑ j ∈ Finset.range (n+1), (u ((j:ℤ)+1) - u (j:ℤ))) / ((n:ℝ)+1)‖ ≤ _
    have ht := Finset.sum_range_sub (fun j : ℕ => u (j:ℤ)) (n+1)
    push_cast at ht
    rw [ht, norm_div,Real.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hu _) (hu _)))
      (by positivity)
  refine ⟨⟨m,hc,hb,?_⟩⟩
  intro u M hu k
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h := step (fun j => u (j-(i+1))) M (fun _ => hu _)
    rw [← h, ← ih]
    exact congrArg m (funext fun j => congrArg u (by ring))
  | pred i ih =>
    have h := step (fun j => u (j- -i)) M (fun _ => hu _)
    rw [← ih, ← h]
    exact congrArg m (funext fun j => congrArg u (by ring))

end
end ZeroSeminorm
