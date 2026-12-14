module

public import AiMath.QuantumProbabilitySigns
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Classical

/-- Finite product-law computations, including biased sampling. -/
noncomputable def finiteMean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ x, w x * X x

theorem finiteMean_mono {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) {X Y : Ω → ℝ} (h : ∀ x, X x ≤ Y x) :
    finiteMean w X ≤ finiteMean w Y :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

theorem finiteMean_const {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∑ x, w x = 1) (c : ℝ) : finiteMean w (fun _ => c) = c := by
  simp only [finiteMean,← Finset.sum_mul,hw,one_mul]

/-- Symmetrization gives a dimension-free MGF bound for any bounded finite law. -/
theorem finite_centered_mgf {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hunit : ∑ x, w x = 1)
    (hX : ∀ x, |X x| ≤ 1) (t : ℝ) :
    finiteMean w (fun x => Real.exp (t*(X x-finiteMean w X))) ≤ Real.exp (2*t^2) := by
  have hj (x) : Real.exp (t*(X x-finiteMean w X)) ≤
      finiteMean w (fun y => Real.exp (t*(X x-X y))) := by
    have h := convexOn_exp.map_sum_le (t:=Finset.univ) (w:=w)
      (p:=fun y => t*(X x-X y)) (fun y _ => hw y) hunit (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    have he : ∑ y, w y*(t*(X x-X y)) = t*(X x-finiteMean w X) := by
      simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
        ← Finset.sum_mul,hunit,one_mul,finiteMean]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      ring
    simpa only [he,finiteMean] using h
  apply (finiteMean_mono hw hj).trans
  have hs : finiteMean w (fun x => finiteMean w (fun y => Real.exp (t*(X x-X y)))) =
      finiteMean w (fun x => finiteMean w (fun y => Real.cosh (t*(X x-X y)))) := by
    simp only [finiteMean]
    have hswap : (∑ x, w x*∑ y, w y*Real.exp (-(t*(X x-X y)))) =
        ∑ x, w x*∑ y, w y*Real.exp (t*(X x-X y)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [show -(t*(X y-X x))=t*(X x-X y) by ring]
      ring
    simp_rw [Finset.mul_sum] at hswap ⊢
    simp only [Real.cosh_eq, add_div, mul_add, mul_div_assoc,
      Finset.sum_add_distrib]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [hswap]
    ring
  rw [hs]
  apply (finiteMean_mono hw (fun x => finiteMean_mono hw (fun y => ?_))).trans
    (by rw [finiteMean_const hunit,finiteMean_const hunit])
  apply (Real.cosh_le_exp_half_sq _).trans
  apply Real.exp_le_exp.mpr
  have hx := abs_le.mp (hX x)
  have hy := abs_le.mp (hX y)
  have hd : (X x-X y)^2 ≤ 4 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hd)]


noncomputable def iidWeight {Ω A : Type*} [Fintype A] (w : Ω → ℝ) (v : A → Ω) : ℝ :=
  ∏ a, w (v a)

theorem finiteMean_iid_product {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (X : A → Ω → ℝ) :
    finiteMean (iidWeight w) (fun v => ∏ a, X a (v a)) =
      ∏ a, finiteMean w (X a) := by
  simp only [finiteMean,iidWeight,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun a x => w x*X a x)).symm

theorem iidWeight_sum_one {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (hw : ∑ x, w x = 1) : ∑ v : A → Ω, iidWeight w v = 1 := by
  simpa only [finiteMean,mul_one,Finset.prod_const_one,hw] using
    finiteMean_iid_product (A:=A) w (fun _ _ => 1)

theorem iidWeight_nonneg {Ω A : Type*} [Fintype A]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (v : A → Ω) : 0 ≤ iidWeight w v :=
  Finset.prod_nonneg fun a _ => hw (v a)

theorem finite_iid_centered_mgf {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w X : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∑ x, w x = 1)
    (hX : ∀ x, |X x| ≤ 1) (t : ℝ) :
    finiteMean (iidWeight w) (fun v : A → Ω =>
      Real.exp (t*∑ a, (X (v a)-finiteMean w X))) ≤
      Real.exp (2*Fintype.card A*t^2) := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  rw [finiteMean_iid_product w (fun _ x => Real.exp (t*(X x-finiteMean w X)))]
  calc
    (∏ _a : A, finiteMean w (fun x => Real.exp (t*(X x-finiteMean w X)))) ≤ ∏ _a : A, Real.exp (2*t^2) := by
      apply Finset.prod_le_prod₀
      · intro a _
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_pos _).le
      · intro a _
        exact finite_centered_mgf w X hw hu hX t
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ,← Real.exp_nat_mul]; congr 1; ring

noncomputable def finiteProb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  finiteMean w (fun x => if E x then 1 else 0)

theorem finite_gaussian_chernoff {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ t, finiteMean w (fun x => Real.exp (t*X x)) ≤ Real.exp (v*t^2/2))
    {t : ℝ} (ht : 0 ≤ t) :
    finiteProb w (fun x => t ≤ X x) ≤ Real.exp (-t^2/(2*v)) := by
  let u := t/v
  have hu : 0 ≤ u := div_nonneg ht hv.le
  apply (finiteMean_mono hw (X:=fun x => if t ≤ X x then 1 else 0)
    (Y:=fun x => Real.exp (u*X x)*Real.exp (-u*t)) ?_).trans
  · calc
      _ = finiteMean w (fun x => Real.exp (u*X x))*Real.exp (-u*t) := by
        simp only [finiteMean,← mul_assoc,← Finset.sum_mul]
      _ ≤ Real.exp (v*u^2/2)*Real.exp (-u*t) :=
        mul_le_mul_of_nonneg_right (hmgf u) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp; ring
  · intro x
    split_ifs with h
    · rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      nlinarith [mul_le_mul_of_nonneg_left h hu]
    · positivity

theorem finiteProb_union {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (E F : Ω → Prop) :
    finiteProb w (fun x => E x ∨ F x) ≤ finiteProb w E+finiteProb w F := by
  unfold finiteProb finiteMean
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf]

theorem finite_iid_average_tail {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A]
    (w X : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∑ x, w x = 1)
    (hX : ∀ x, |X x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    finiteProb (iidWeight w) (fun v : A → Ω =>
      t ≤ |(∑ a, X (v a))/Fintype.card A - finiteMean w X|) ≤
      2*Real.exp (-(Fintype.card A:ℝ)*t^2/8) := by
  let Z : (A → Ω) → ℝ := fun v => ∑ a, (X (v a)-finiteMean w X)
  have hN : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hm (r : ℝ) : finiteMean (iidWeight w) (fun v : A → Ω => Real.exp (r*Z v)) ≤
      Real.exp ((4*Fintype.card A)*r^2/2) := by
    simpa only [Z,show ∀ x : ℝ, 2*(Fintype.card A:ℝ)*x^2 =
      (4*Fintype.card A)*x^2/2 by intro x; ring] using finite_iid_centered_mgf (A:=A) w X hw hu hX r
  have hp := finite_gaussian_chernoff (iidWeight w) Z (iidWeight_nonneg hw)
    (by positivity : 0 < (4:ℝ)*Fintype.card A) hm (mul_nonneg hN.le ht)
  have hn := finite_gaussian_chernoff (iidWeight w) (fun v => -Z v) (iidWeight_nonneg hw)
    (by positivity : 0 < (4:ℝ)*Fintype.card A)
    (by intro r; simpa only [mul_neg,neg_mul,neg_sq] using hm (-r)) (mul_nonneg hN.le ht)
  have he (v : A → Ω) : (Fintype.card A:ℝ)*t ≤ |Z v| ↔
      t ≤ |(∑ a, X (v a))/Fintype.card A - finiteMean w X| := by
    have hz : Z v = (Fintype.card A:ℝ)*((∑ a, X (v a))/Fintype.card A-finiteMean w X) := by
      dsimp [Z]
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    rw [hz,abs_mul,abs_of_pos hN]
    exact mul_le_mul_iff_right₀ hN
  have hs := finiteProb_union (iidWeight_nonneg hw)
    (fun v : A → Ω => (Fintype.card A:ℝ)*t ≤ Z v)
    (fun v : A → Ω => (Fintype.card A:ℝ)*t ≤ -Z v)
  have hb : finiteProb (iidWeight w) (fun v : A → Ω => (Fintype.card A:ℝ)*t ≤ |Z v|) ≤
      2*Real.exp (-((Fintype.card A:ℝ)*t)^2/(2*(4*Fintype.card A))) := by
    simpa only [le_abs,two_mul] using hs.trans (add_le_add hp hn)
  have hex : -((Fintype.card A:ℝ)*t)^2/(2*(4*Fintype.card A)) =
      -(Fintype.card A:ℝ)*t^2/8 := by field_simp; ring
  simpa only [hex,he] using hb

theorem finiteMean_iid_eval {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (hu : ∑ x, w x = 1) (X : Ω → ℝ) (a : A) :
    finiteMean (iidWeight w) (fun v : A → Ω => X (v a)) = finiteMean w X := by
  have h := finiteMean_iid_product w (fun b x => if b=a then X x else 1)
  simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true] at h
  have he (b) : finiteMean w (fun x => if b=a then X x else 1) =
      if b=a then finiteMean w X else 1 := by
    by_cases h : b=a <;> simp only [h,ite_true,ite_false]
    exact finiteMean_const hu 1
  simpa only [he,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using h

theorem finiteMean_iid_pair {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (hu : ∑ x, w x = 1) (X Y : Ω → ℝ) (a b : A) (hab : a ≠ b) :
    finiteMean (iidWeight w) (fun v : A → Ω => X (v a)*Y (v b)) =
      finiteMean w X * finiteMean w Y := by
  have h := finiteMean_iid_product w (fun i x =>
    (if i=a then X x else 1)*(if i=b then Y x else 1))
  simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true] at h
  have he (i) : finiteMean w (fun x =>
      (if i=a then X x else 1)*(if i=b then Y x else 1)) =
      (if i=a then finiteMean w X else 1)*(if i=b then finiteMean w Y else 1) := by
    by_cases ha : i=a
    · subst i
      simp [hab,finiteMean]
    · by_cases hb : i=b
      · subst i
        simp [Ne.symm hab,finiteMean]
      · simpa only [ha,hb,ite_false,mul_one] using finiteMean_const hu 1
  simpa only [he,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using h

theorem finiteProb_iid_collision {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (hu : ∑ x, w x = 1) (a b : A) (hab : a ≠ b) :
    finiteProb (iidWeight w) (fun v : A → Ω => v a=v b) = ∑ x, (w x)^2 := by
  have he (v : A → Ω) : (if v a=v b then (1:ℝ) else 0) =
      ∑ x, (if v a=x then (1:ℝ) else 0)*(if v b=x then 1 else 0) := by
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [eq_comm]
  simp only [finiteProb,he,finiteMean,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h := finiteMean_iid_pair w hu (fun y => if y=x then 1 else 0)
    (fun y => if y=x then 1 else 0) a b hab
  simpa [finiteMean,pow_two] using h

theorem finiteProb_exists_le_sum {Ω Z : Type*} [Fintype Ω] [Fintype Z]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (E : Z → Ω → Prop) :
    finiteProb w (fun x => ∃ z, E z x) ≤ ∑ z, finiteProb w (E z) := by
  simp only [finiteProb,finiteMean]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  split_ifs with h
  · obtain ⟨z,hz⟩ := h
    apply le_trans _ (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun z => if E z x then (1:ℝ) else 0) (by intros; split <;> positivity) (Finset.mem_univ z))
    simp [hz]
  · exact Finset.sum_nonneg fun z _ => by split <;> positivity

theorem finiteProb_iid_collision_bound {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∑ x, w x = 1) :
    finiteProb (iidWeight w) (fun v : A → Ω => ¬Function.Injective v) ≤
      (Fintype.card A:ℝ)^2 * ∑ x, (w x)^2 := by
  have he : (fun v : A → Ω => ¬Function.Injective v) =
      (fun v => ∃ a : A × A, a.1≠a.2 ∧ v a.1=v a.2) := by
    funext v
    simp only [Function.Injective,not_forall,Classical.not_imp]
    apply propext
    constructor
    · rintro ⟨a,b,hab,hne⟩
      exact ⟨(a,b),hne,hab⟩
    · rintro ⟨⟨a,b⟩,hne,hab⟩
      exact ⟨a,b,hab,hne⟩
  rw [he]
  apply (finiteProb_exists_le_sum (iidWeight_nonneg hw) _).trans
  calc
    _ ≤ ∑ _a : A × A, ∑ x, (w x)^2 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a.1=a.2
      · simp only [ha,ne_eq,not_true_eq_false,false_and,finiteProb,finiteMean,ite_false,mul_zero,Finset.sum_const_zero]
        exact Finset.sum_nonneg fun x _ => sq_nonneg _
      · simpa only [ne_eq,ha,not_false_eq_true,true_and] using (finiteProb_iid_collision w hu a.1 a.2 ha).le
    _ = _ := by simp [Fintype.card_prod,pow_two,mul_assoc]


#print axioms finiteProb_iid_collision_bound
#print axioms finite_iid_average_tail
end AiMath.Quantum
