module

public import Proofs.Homogenize

@[expose] public section

namespace ZeroSeminorm.Digits

open Filter Bar
noncomputable section

namespace Charts
variable {E K : Type} [Group E] [Group K] {j : E →* K} {b : ℕ} (p : Charts j b)

def eval (f : E → ℝ) (x : K) (m : ℕ) :=
  (∑ i, f (p.coord m i x)) / (b^m : ℕ)

def liftQuasi (f : E → ℝ) (x : K) := value (p.eval f x)

include p in
theorem denom (m : ℕ) : 0 < ((b^m : ℕ):ℝ) := by
  exact_mod_cast pow_pos p.pos m

theorem liftQuasi_diag (f : E → ℝ) (x : E) : p.liftQuasi f (j x) = f x := by
  refine (value_eventual (v:=fun _ => f x) ?_).trans (value_const _)
  filter_upwards [p.diag x] with m hm
  simp only [eval,hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (p.denom m).ne'

theorem liftQuasi_deviation {f : E → ℝ} {D : ℝ} (h : deviation f D) : deviation (p.liftQuasi f) D := by
  intro x y
  unfold liftQuasi
  rw [← map_sub,← map_sub]
  apply value_abs
  filter_upwards [p.shift x y] with m hm
  simp only [Pi.sub_apply,eval,← sub_div,hm]
  rw [← Equiv.sum_comp (p.twist m x) (fun i => f (p.coord m i y)),
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,abs_div,abs_of_pos (p.denom m),
    div_le_iff₀ (p.denom m)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _ => D)
    (fun i _ => h _ _)).trans ?_)
  simp [mul_comm]

theorem powers (x : K) (hx : p.weight x = 1) (k : ℕ) :
    ∀ᶠ m in atTop, ∀ i, p.coord m i (x^k) = (p.coord m i x)^k := by
  induction k with
  | zero =>
    filter_upwards [p.diag 1] with m hm
    simpa using hm
  | succ k ih =>
    filter_upwards [p.shift x (x^k),ih] with m hm hk
    intro i
    rw [pow_succ',hm,p.trivial _ x hx,Equiv.Perm.one_apply,hk,pow_succ']

theorem liftQuasi_homogeneous {f : E → ℝ} (h : homogeneous f) (x : K)
    (hx : p.weight x = 1) (k : ℕ) : p.liftQuasi f (x^k) = k * p.liftQuasi f x := by
  change value _ = (k:ℝ) • value _
  rw [← map_smul]
  apply value_eventual
  filter_upwards [p.powers x hx k] with m hm
  unfold homogeneous at h
  simp only [Pi.smul_apply,smul_eq_mul,eval,hm,h,← Finset.mul_sum,mul_div_assoc]

include p in
theorem quasi : extendsDefect j := by
  intro D f bnd h
  have b' := p.liftQuasi_deviation bnd
  have h' := homog_homogeneous b'
  have fix : ∀ x, p.weight x = 1 → homog (p.liftQuasi f) x = p.liftQuasi f x :=
    fun x hx => homog_on (p.liftQuasi_homogeneous h x hx)
  refine ⟨homog (p.liftQuasi f),cyclic_extension p.weight h' (homog_deviation b') ?_,h',?_⟩
  · intro x y hx hy
    rw [fix (x*y) (by simp [hx,hy]),fix _ hx,fix _ hy]
    exact b' x y
  · intro x
    rw [fix _ (p.supported x),p.liftQuasi_diag]

end Charts

theorem strengthened (E : Type) [Group E] [Countable E] (h : commutator E = ⊤) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧
      (∀ R : Type, ∀ [CommRing R], ∀ n, homology_injective j R n) ∧
      (∀ n, ∀ x : C E n, cost (induced j n x) = cost x) ∧
      (∀ n, Diagonal.hasSection j n) ∧ extendsDefect j ∧ isometric j := by
  obtain ⟨K,gK,hK,j,hj,⟨p⟩,⟨q⟩⟩ := duplex E h
  exact ⟨K,gK,hK,j,hj,fun _ _ _ => coprime_injection p q,fun _ => cost_preserved p,
    p.boundedSection,p.quasi,p.quasi.isometry⟩

end
end ZeroSeminorm.Digits
