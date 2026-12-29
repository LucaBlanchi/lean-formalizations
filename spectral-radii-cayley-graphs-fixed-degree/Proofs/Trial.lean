module
public import Proofs.Bundle
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

variable {G I : Type} [Group G] [Fintype I] {S : I → G}
open Function

/-- A nonzero nonnegative subsolution with finite support. -/
def Trial (S : I → G) (l : ℝ) :=
  ∃ f : G → ℝ, 0 < f 1 ∧ (∀ x, 0 ≤ f x) ∧ (support f).Finite ∧
    ∀ x, l * f x ≤ adj S f x

theorem finite_steps (S : I → G) (n : ℕ) : (support (steps S n)).Finite := by
  refine (finite_range (fun w : Fin n → I => ((List.ofFn w).map S).prod⁻¹)).subset ?_
  intro g h
  by_contra hn
  apply h
  rw [steps_count]
  apply Finset.sum_eq_zero
  intro w _
  rw [mass,ite_eq_right]
  exact fun e => hn ⟨w,(inv_eq_of_mul_eq_one_left e)⟩

theorem exists_trial {x l : ℝ} (ht : Top S x) (hp : 0 < l) (hl : l < x) : Trial S l := by
  have hn : ¬ ∀ n : ℕ, steps S n 1 ≤ l^n := fun h => hl.not_ge (ht.2 ⟨hp.le,h⟩)
  push Not at hn
  obtain ⟨n,h⟩ := hn
  cases n with
  | zero => simp [mass] at h
  | succ n =>
    have aux (k : ℕ) : ∃ f : G → ℝ, 0 < f 1 ∧ (∀ x, 0 ≤ f x) ∧ (support f).Finite ∧
        ∀ x, adj S f x - l*f x = steps S (k+1) x - l^(k+1)*mass x := by
      induction k with
      | zero =>
        exact ⟨steps S 0,by simp [mass],nn _ _,finite_steps _ _,fun x => by
          rw [pow_one,steps_succ,steps_zero]⟩
      | succ k ih =>
        obtain ⟨f,h1,hp',hf,he⟩ := ih
        refine ⟨fun x => steps S (k+1) x + l*f x,
          add_pos_of_nonneg_of_pos (nn _ _ _) (mul_pos hp h1),
          fun x => add_nonneg (nn _ _ _) (mul_nonneg hp.le (hp' _)),?_,?_⟩
        · apply ((finite_steps S (k+1)).union hf).subset
          intro g hg
          by_contra he
          rw [mem_union,mem_support,mem_support] at he
          push Not at he
          exact hg (by simp [he.1,he.2])
        intro x
        rw [steps_succ _ (k+1),pow_succ _ (k+1)]
        have hh := he x
        simp only [adj,Finset.sum_add_distrib,← Finset.mul_sum] at hh ⊢
        linarith [congrArg (fun z => l*z) hh]
    obtain ⟨f,h1,hp',hf,he⟩ := aux n
    refine ⟨f,h1,hp',hf,fun g => sub_nonneg.mp ?_⟩
    rw [he,mass]
    split
    · subst g;linarith
    · simpa using nn S (n+1) g

theorem trial_le_super {a b : ℝ} (h : Trial S a) (h' : Super S b) : a ≤ b := by
  obtain ⟨f,h1,hp,hf,hl⟩ := h
  obtain ⟨g,hg,hu⟩ := h'
  have one : (1:G) ∈ hf.toFinset := hf.mem_toFinset.mpr h1.ne'
  obtain ⟨x,hx,he⟩ := Finset.exists_max_image hf.toFinset (fun y => f y / g y) ⟨1,one⟩
  have fx : 0 < f x := (hp x).lt_of_ne (Ne.symm (show f x ≠ 0 from hf.mem_toFinset.mp hx))
  have ratio (y : G) : f y * g x ≤ f x * g y := by
    by_cases h : y ∈ hf.toFinset
    · exact (div_le_div_iff₀ (hg y) (hg x)).mp (he _ h)
    · have h0 : f y = 0 := not_ne_iff.mp (fun hn => h (hf.mem_toFinset.mpr hn))
      rw [h0,zero_mul];exact mul_nonneg fx.le (hg _).le
  have cmp : adj S f x * g x ≤ f x * adj S g x := by
    rw [adj,adj,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ratio _
  apply le_of_mul_le_mul_right _ (mul_pos fx (hg x))
  linarith [mul_le_mul_of_nonneg_right (hl x) (hg x).le,
    mul_le_mul_of_nonneg_left (hu x) fx.le]

theorem trial_le_top {a b : ℝ} (hm : Sym S) (h : Trial S a) (ht : Top S b) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun _ hb =>
    trial_le_super h (super_of_bound_of_words hm.word ht.1 hb)

end
end SpectralRadii.Walk
