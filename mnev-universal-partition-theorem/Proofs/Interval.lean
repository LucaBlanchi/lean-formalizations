module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace Mnev.Interval

variable {I : Type} [Fintype I] {a b : I → ℝ} {x y : ℝ}

def region (a b : I → ℝ) (x : ℝ) := ∀ i, 0 < a i + b i * x

def slope (a b : I → ℝ) (x : ℝ) (i : I) := b i / (a i + b i * x)

def flatten (a b : I → ℝ) (x : ℝ) := x - ∑ i, slope a b x i

omit [Fintype I] in
lemma inside (p : region a b x) (q : region a b y) {t : ℝ} (h : t ∈ Set.Icc x y) :
    region a b t := by
  intro i
  rcases le_total (b i) 0 with l|l
  · linarith [q i,mul_le_mul_of_nonpos_left h.2 l]
  linarith [p i,mul_le_mul_of_nonneg_left h.1 l]

omit [Fintype I] in
lemma decrease (p : region a b x) (q : region a b y) (e : x ≤ y) (i : I) :
    slope a b y i ≤ slope a b x i := by
  apply (div_le_div_iff₀ (q i) (p i)).mpr
  linarith [mul_le_mul_of_nonneg_left e (sq_nonneg (b i))]

lemma strict (p : region a b x) (q : region a b y) (e : x < y) : flatten a b x < flatten a b y :=
  by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => decrease p q e.le i
    unfold flatten; linarith

lemma unique (p : region a b x) (q : region a b y) (e : flatten a b x = flatten a b y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((strict p q h).ne e).elim
  · exact h
  exact ((strict q p h).ne e.symm).elim

/-- Move left until one logarithmic derivative grows by M. If all slopes
are nonpositive it suffices to move left by M. -/
lemma move (p : region a b x) {M : ℝ} (hp : 0 < M) :
    ∃ t ≤ x, region a b t ∧ flatten a b t ≤ flatten a b x - M := by
  classical
  by_cases hv : ∃ i, 0 < slope a b x i
  · obtain ⟨i,hi⟩ := hv
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (slope a b x) ⟨i,Finset.mem_univ _⟩
    let r := slope a b x j
    have hr : 0 < r := hi.trans_le (hj i (Finset.mem_univ _))
    let d := M / (r * (M+r))
    have dp : 0 < d := by unfold d; positivity
    have small : r*d < 1 := by
      unfold d
      field_simp
      linarith
    have h : region a b (x-d) := by
      intro k
      have l := mul_lt_of_lt_one_right (p k)
        ((mul_le_mul_of_nonneg_right (hj k (Finset.mem_univ _)) dp.le).trans_lt small)
      unfold slope at l
      rw [← mul_assoc,mul_div_cancel₀ _ (p k).ne'] at l
      linarith
    have eq : slope a b (x-d) j = r + M := by
      have j0 : b j = r * (a j + b j*x) := (div_mul_cancel₀ _ (p j).ne').symm
      have hh : a j + b j * (x-d) = (a j + b j*x)*(1-r*d) := by
        linear_combination -d * j0
      unfold slope
      rw [hh]
      apply (div_eq_iff (mul_pos (p j) (sub_pos.mpr small)).ne').mpr
      calc
        _ = _ := j0
        _ = _ := by unfold d; field_simp; ring
    have l := Finset.single_le_sum (f := fun i => slope a b (x-d) i - slope a b x i)
      (fun i _ => sub_nonneg.mpr (decrease h p (sub_le_self x dp.le) i)) (Finset.mem_univ j)
    rw [eq,Finset.sum_sub_distrib] at l
    change r + M - r ≤ _ at l
    exact ⟨x-d,sub_le_self _ dp.le,h,by unfold flatten; linarith⟩
  have t : region a b (x-M) := by
    intro i
    have u : b i ≤ 0 := not_lt.mp fun n => hv ⟨i,div_pos n (p i)⟩
    linarith [p i,mul_nonpos_of_nonpos_of_nonneg u hp.le]
  have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => decrease t p (sub_le_self x hp.le) i
  exact ⟨x-M,sub_le_self _ hp.le,t,by unfold flatten; linarith⟩

lemma lower (p : region a b x) (y : ℝ) : ∃ t ≤ x, region a b t ∧ flatten a b t ≤ y := by
  obtain ⟨t,u,v,w⟩ := move p (M := |flatten a b x - y| + 1) (by positivity)
  exact ⟨t,u,v,by linarith [le_abs_self (flatten a b x - y)]⟩

lemma derivative (p : region a b x) : ∃ d : ℝ, 0 < d ∧ HasDerivAt (flatten a b) d x := by
  let r (i : I) := -(b i ^ 2) / ((a i + b i*x)^2)
  have f (i : I) : HasDerivAt (fun z => slope a b z i) (r i) x := by
    have h := (hasDerivAt_const x (b i)).div (((hasDerivAt_id' x).const_mul (b i)).const_add (a i))
      (show a i + b i*x ≠ 0 from (p i).ne')
    simpa [r,slope,Pi.div_def,pow_two] using h
  refine ⟨1 - ∑ i, r i,?_,(hasDerivAt_id' x).sub (HasDerivAt.fun_sum
    (A := fun i t => slope a b t i) (fun i _ => f i))⟩
  have v : ∑ i, r i ≤ 0 :=
    Finset.sum_nonpos (fun i _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sq_nonneg _))
  linarith

lemma onto (p : region a b x) (y : ℝ) : ∃ t, region a b t ∧ flatten a b t = y := by
  obtain ⟨l,hl,pl,fl⟩ := lower p y
  have neg : region a (-b) (-x) := by simpa [region] using p
  obtain ⟨r,hr,pr,fr⟩ := lower neg (-y)
  have qr : region a b (-r) := by simpa [region] using pr
  have yr : y ≤ flatten a b (-r) := by
    have e : flatten a (-b) r = -flatten a b (-r) := by
      simp only [flatten,slope,Pi.neg_apply,mul_neg,neg_mul,neg_div,Finset.sum_neg_distrib]
      ring
    linarith
  have c : ContinuousOn (flatten a b) (Set.Icc l (-r)) := by
    intro z hz
    obtain ⟨_,_,u⟩ := derivative (inside pl qr hz)
    exact u.continuousAt.continuousWithinAt
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (hl.trans (by linarith)) c (show y ∈ _ from ⟨fl,yr⟩)
  exact ⟨t,inside pl qr ht,eq⟩

end Mnev.Interval
