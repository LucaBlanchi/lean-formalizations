module
public import Proofs.Walk
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

def Top (S : I → G) (l : ℝ) := IsLeast {x | Bound S x} l

theorem top_exists (S : I → G) : ∃ l, Top S l := by
  let T := {x | Bound S x}
  have ht : T.Nonempty := ⟨_,Nat.cast_nonneg (Fintype.card I),fun n => steps_bound _ n _⟩
  have hh : IsClosed T := by
    change IsClosed {x | 0 ≤ x ∧ ∀ n, steps S n 1 ≤ x^n}
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun n => isClosed_le continuous_const (continuous_id.pow n))
  exact ⟨sInf T,hh.csInf_mem ht ⟨0,fun _ h => h.1⟩,fun _ hx => csInf_le ⟨0,fun _ h => h.1⟩ hx⟩

def res (S : I → G) (t : ℝ) (g : G) : ℝ := t * ∑' n : ℕ, steps S n g * t^n

variable {l t : ℝ}

theorem resolvent_sums_of_words (hm : ∀ g, ∃ w : List I, (w.map S).prod = g) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (g : G) : Summable (fun n => steps S n g * t^n) := by
  obtain ⟨w,rfl⟩ := hm g
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (nn _ _ _) (pow_nonneg ht.le _))
    (fun n => ?_) ((summable_geometric_of_lt_one (mul_nonneg hl.1 ht.le) h).mul_right (l^w.length))
  rw [mul_pow,mul_right_comm,← pow_add]
  have e := propagate S (g := 1) w n
  rw [one_mul] at e
  exact mul_le_mul_of_nonneg_right (e.trans (hl.2 _)) (pow_nonneg ht.le _)

theorem res_pos_of_words (hm : ∀ g, ∃ w : List I, (w.map S).prod = g) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (g : G) : 0 < res S t g := by
  obtain ⟨w,hw⟩ := hm g⁻¹
  have e := propagate S (g := g) w 0
  rw [hw,mul_inv_cancel,steps_zero,Nat.zero_add,mass,ite_eq_left rfl] at e
  exact mul_pos ht ((resolvent_sums_of_words hm hl ht h g).tsum_pos
    (fun n => mul_nonneg (nn _ _ _) (pow_nonneg ht.le _)) w.length
      (mul_pos (by linarith) (pow_pos ht _)))

theorem res_eq_of_words (hm : ∀ g, ∃ w : List I, (w.map S).prod = g) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (g : G) : t⁻¹ * res S t g = mass g + adj S (res S t) g := by
  rw [res,inv_mul_cancel_left₀ ht.ne',(resolvent_sums_of_words hm hl ht h g).tsum_eq_zero_add,
    steps_zero,pow_zero,mul_one]
  congr 1
  unfold adj res
  simp_rw [← Summable.tsum_mul_left t (resolvent_sums_of_words hm hl ht h _)]
  rw [← Summable.tsum_finsetSum (f := fun i n => t * (steps S n (g * S i) * t^n))
    (s := Finset.univ) (fun i _ => (resolvent_sums_of_words hm hl ht h _).mul_left t)]
  apply tsum_congr
  intro n
  rw [steps_succ,adj,← Finset.mul_sum,← Finset.sum_mul,pow_succ]
  ring

theorem super_of_bound_of_words (hm : ∀ g, ∃ w : List I, (w.map S).prod = g) (hl : Bound S l) {b : ℝ} (hb : l < b) : Super S b := by
  have hp := hl.1.trans_lt hb
  have h : l * b⁻¹ < 1 := by rw [← div_eq_mul_inv,div_lt_one hp]; exact hb
  refine ⟨res S b⁻¹,res_pos_of_words hm hl (inv_pos.mpr hp) h,fun g => ?_⟩
  have e := res_eq_of_words hm hl (inv_pos.mpr hp) h g
  rw [inv_inv] at e
  rw [e]
  exact le_add_of_nonneg_left (nn S 0 g)

theorem resolvent_sums (hm : Mark S) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (g : G) : Summable (fun n => steps S n g * t^n) :=
  resolvent_sums_of_words hm.word hl ht h g

theorem res_pos (hm : Mark S) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (g : G) : 0 < res S t g :=
  res_pos_of_words hm.word hl ht h g

theorem res_eq (hm : Mark S) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (g : G) : t⁻¹ * res S t g = mass g + adj S (res S t) g :=
  res_eq_of_words hm.word hl ht h g

theorem super_of_bound (hm : Mark S) (hl : Bound S l) {b : ℝ} (hb : l < b) : Super S b :=
  super_of_bound_of_words hm.word hl hb

theorem top_of_super (hm : Mark S) (h : Super S l) (lo : ∀ b, Super S b → l ≤ b) :
    Top S l :=
  ⟨super_bound _ h,fun _ hb => le_of_forall_gt_imp_ge_of_dense fun _ hx =>
    lo _ (super_of_bound hm hb hx)⟩

/-- At every root the admissible deficit is at most the reciprocal of the
diagonal Green function. Bound the partial sums by a supersolution. -/
theorem deficit (hm : Mark S) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (f : G → ℝ) (hf : ∀ x, 0 < f x) (hb : ∀ x, adj S f x ≤ t⁻¹ * f x) :
    res S t 1 * (t⁻¹ * f 1 - adj S f 1) ≤ f 1 := by
  let c := t⁻¹ * f 1 - adj S f 1
  have H (g : G) : t * (mass g * c + adj S f g) ≤ f g := by
    rw [← le_inv_mul_iff₀ ht]
    unfold mass
    split
    · subst g; dsimp [c]; linarith
    · simpa using hb g
  have aux (n : ℕ) (g : G) : t * (∑ k ∈ Finset.range n, steps S k g * t^k) * c ≤ f g := by
    induction n generalizing g with
    | zero => simpa using (hf g).le
    | succ n ih =>
      rw [Finset.sum_range_succ',steps_zero,pow_zero,mul_one]
      simp_rw [steps_succ,adj,pow_succ,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine le_trans ?_ (H g)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ht.le
      rw [add_mul,add_comm]
      apply add_le_add le_rfl
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => le_trans ?_ (ih (g * S i))
      rw [Finset.mul_sum]
      exact le_of_eq (by simp_rw [mul_comm t (_ * _),mul_assoc])
  change t * _ * c ≤ _
  rw [mul_assoc]
  exact le_of_tendsto (((resolvent_sums hm hl ht h 1).hasSum.tendsto_sum_nat.mul_const c).const_mul t)
    (Eventually.of_forall fun n => by rw [← mul_assoc]; exact aux n 1)

end
end SpectralRadii.Walk
