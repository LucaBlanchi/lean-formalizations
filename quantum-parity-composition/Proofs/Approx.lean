module

public import Proofs.SOSUpper
import Mathlib.Tactic.Linarith

/-! Approximate degree via separation from a sign-valued uniform ball. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A B : Type} [Fintype W] [Fintype A] [Fintype B] {q d : ℕ} {ε δ : ℝ}

theorem approx_dual (g : Cube B → Bool) (hh : 0 < 1-2*δ)
    (hd : ∀ u ∈ low B d, ¬ ∀ x, |sign (g x)-u x| ≤ 1-2*δ) :
    ∃ ψ : Vec (Cube B), dual ψ d ∧ 1-2*δ ≤ ∑ y,ψ y * sign (g y) := by
  let z := fun y => sign (g y)
  let s := {u : Vec (Cube B) | ∀ i, |z i-u i| < 1-2*δ}
  have hs : Convex ℝ s := by
    intro x hx y hy a b ha hb he i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [abs_lt]
    have h := abs_lt.mp (hx i)
    have k := abs_lt.mp (hy i)
    have hu : ∀ p r t : ℝ, p < t → r < t → a*p+b*r<t := by
      intro p r t hp hr
      rcases ha.eq_or_lt with h|h
      · rw [← h] at he ⊢
        rw [zero_add] at he;simpa [he] using hr
      nlinarith [mul_lt_mul_of_pos_left hp h,mul_le_mul_of_nonneg_left hr.le hb,
        congrArg (·*t) he]
    constructor
    · nlinarith [hu (-(z i-x i)) (-(z i-y i)) (1-2*δ) (by linarith) (by linarith),
        congrArg (·*z i) he]
    · nlinarith [hu _ _ _ h.2 k.2,congrArg (·*z i) he]
  have ho : IsOpen s := by
    unfold s
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (continuous_const.sub (continuous_apply i)).abs continuous_const
  obtain ⟨l,c,lt,ge⟩ := geometric_hahn_banach_open hs ho
    (low B d).convex (Set.disjoint_left.mpr fun {v} hv he => hd _ he (fun i => (hv i).le))
  have hc : c ≤ 0 := by simpa using ge 0 (low B d).zero_mem
  have van (v) (hv : v ∈ low B d) : l v = 0 := by
    by_contra hn
    have := ge _ ((low B d).smul_mem ((c-1)/l v) hv)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn] at this
    linarith
  have neg : l z < 0 := lt_of_lt_of_le (lt z (by intro i;simpa using hh)) hc
  let a := fun i => -l (basis i)
  have he (v) : inner a v = -l v := by
    have eq : v = ∑ i, v i • basis i := by ext;simp [Finset.sum_apply,basis]
    conv => rhs;rw [eq,map_sum]
    simp [inner,a,mul_comm]
  let M := ∑ i,|a i|
  have hm : 0 < M := by
    have h : ∃ i, a i ≠ 0 := by
      by_contra! h
      have hz := he z
      simp [inner,h] at hz
      linarith
    obtain ⟨i,hi⟩ := h
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr hi⟩
  let ψ := fun i => a i / M
  have hψ (v) : inner ψ v = -l v / M := by
    rw [← he]
    simp only [ψ,inner,div_eq_mul_inv,sum_mul];exact sum_congr rfl fun _ _ => by ring
  refine ⟨ψ,⟨?_,fun v hv => by rw [hψ,van v hv,neg_zero,zero_div]⟩,?_⟩
  · simp only [ψ,abs_div,abs_of_pos hm];simp only [div_eq_mul_inv,← sum_mul];exact mul_inv_cancel₀ hm.ne'
  change 1-2*δ ≤ inner ψ z
  rw [hψ]
  by_contra! h
  let b := -l z/M
  have hb : 0 < b := div_pos (neg_pos.mpr neg) hm
  let v := fun i => if a i < 0 then -b else b
  have hv : z-v ∈ s := by
    intro i
    simp only [Pi.sub_apply,sub_sub_cancel]
    unfold v
    split <;>simpa [abs_of_pos hb] using h
  have hv' : inner a v = -l z := by
    calc
      _ = ∑ i,|a i| * b := sum_congr rfl fun i _ => by
        by_cases hi : a i < 0
        · simp [v,hi,abs_of_neg hi]
        simp [v,hi,abs_of_nonneg (le_of_not_gt hi)]
      _ = _ := by rw [← sum_mul];exact mul_div_cancel₀ _ hm.ne'
  rw [he] at hv'
  have := (lt _ hv).trans_le hc
  rw [map_sub] at this
  linarith

theorem signed_entry {u v : Vec W} (hu : inner u u = 1) (hv : inner v v = 1)
    (b : Bool) : sign b * inner u v ≤ 1 := by
  have hh := pos (u-sign b • v)
  rw [sub_left,sub_right,sub_right,scale_right,scale_left,scale_left,scale_right,
    hu,hv,mul_one,sign_mul,symm v] at hh
  linarith

theorem wrong_sign (c r : ℝ) (b : Bool) (h : 1-2*ε ≤ sign b*r) (k : sign b*r ≤ 1) :
    (1-ε)*(c*sign b)-ε*|c| ≤ c*r := by
  have he : |c| = |c*sign b| := by simp [abs_mul]
  rw [he]
  have eq : c*r = (c*sign b)*(sign b*r) := by
    rw [mul_assoc,← mul_assoc (sign b),sign_mul,one_mul]
  rw [eq]
  rcases le_total 0 (c*sign b) with h₁|h₁
  · rw [abs_of_nonneg h₁]
    nlinarith only [mul_le_mul_of_nonneg_left h h₁]
  rw [abs_of_nonpos h₁]
  nlinarith only [mul_le_mul_of_nonpos_left k h₁]

theorem approximate (f : Cube A → Bool) (g : Cube B → Bool) (hε : 0 ≤ ε) (h : ε < 1/2)
    (hδ : 0 < δ) (k : δ < 1/2) (hk : ε + (1-ε)*δ < 1/2)
    (hd : ∀ u ∈ low B d, ¬ ∀ x, |sign (g x)-u x| ≤ 1-2*δ) :
    L f (ε+(1-ε)*δ) + d ≤ L (xorFn f g) ε := by
  obtain ⟨ψ,hp,hs⟩ := approx_dual (d:=d) g (by linarith : 0 < 1-2*δ) hd
  obtain ⟨W,hw,U,a,b,hU,ha,hb,hbnd⟩ := ampl_L (xorFn f g) hε
  have he : 0 ≤ 1-ε := by linarith
  have hh (x : Cube A) : 1-2*(ε+(1-ε)*δ) ≤ sign (f x)*(∑ y,ψ y * inner b (U (combine x y) a)) := by
    calc
      _ = (1-ε)*(1-2*δ)-ε*1 := by ring
      _ ≤ (1-ε)*(∑ y,ψ y*sign (g y))-ε*(∑ y,|ψ y|) := by
        rw [hp.1]
        linarith only [mul_le_mul_of_nonneg_left hs he]
      _ ≤ _ := by
        rw [mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
        refine sum_le_sum fun y _ => ?_
        have hu := hbnd (combine x y)
        have hv := signed_entry hb ((hU.norm (combine x y) a).trans ha) (xorFn f g (combine x y))
        change 1-2*ε ≤ sign (Bool.xor (f x) (g y))*_ at hu
        change sign (Bool.xor (f x) (g y))*_ ≤ 1 at hv
        rw [sign_xor,mul_comm (sign (f x)),mul_assoc] at hu hv
        rw [mul_left_comm (sign (f x))]
        exact wrong_sign _ _ _ hu hv
  have hq : d ≤ L (xorFn f g) ε := by
    by_contra! hlt
    specialize hh (fun _ => false)
    rw [extract_zero hU hp hlt,mul_zero] at hh
    linarith
  obtain ⟨J,K,V,hJ,hK,hV,hentry⟩ := extract_all hU hp
  have hv : amplitude f (ε+(1-ε)*δ) (L (xorFn f g) ε - d) :=
    ⟨_,inferInstance,V,J a,K b,hV,(hJ a a).trans ha,(hK b b).trans hb,fun x => by rw [hentry];exact hh x⟩
  have ht := (ampl_iff (add_nonneg hε (mul_nonneg he hδ.le))).mp hv
  omega

end ParityComposition
