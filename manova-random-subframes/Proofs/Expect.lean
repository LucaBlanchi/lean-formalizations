module

public import Proofs.Definitions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Finset Function

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {f g : Bits ι → ℝ}
abbrev Density (p : ℝ) := 0 ≤ p ∧ p ≤ 1

def E (p : ℝ) (f : Bits ι → ℝ) := ∑ b, mass p b * f b

omit [DecidableEq ι] in
theorem mass_pos (hp : Density p) (b : Bits ι) : 0 ≤ mass p b :=
  prod_nonneg fun _ _ => by unfold prob;split;exact hp.1;exact sub_nonneg.mpr hp.2

theorem mass_sum (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ b : Bits ι, mass p b = 1 := by
  rw [show (∑ b : Bits ι, mass p b) = ∏ _i : ι, ∑ x, prob p x from
    (Fintype.prod_sum (fun (_ : ι) (x : Bool) => prob p x)).symm]
  simp [prob]

theorem E_mono (hp : Density p) (h : ∀ b, f b ≤ g b) : E p f ≤ E p g :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (mass_pos hp b)

theorem E_pos (hp : Density p) (h : ∀ b, 0 ≤ f b) : 0 ≤ E p f :=
  sum_nonneg fun b _ => mul_nonneg (mass_pos hp b) (h b)

theorem E_const (ι : Type) [Fintype ι] [DecidableEq ι] (p a : ℝ) :
    E p (fun _ : Bits ι => a) = a := by rw [E,← sum_mul,mass_sum,one_mul]

theorem E_add (p : ℝ) (f g : Bits ι → ℝ) : E p (fun b => f b + g b) = E p f + E p g := by
  simp only [E,mul_add,sum_add_distrib]

theorem E_mul (p a : ℝ) (f : Bits ι → ℝ) : E p (fun b => a * f b) = a * E p f := by
  simp only [E,mul_sum,←mul_assoc,mul_comm _ a]

theorem E_sum [Fintype J] (p : ℝ) (f : J → Bits ι → ℝ) :
    E p (fun b => ∑ i, f i b) = ∑ i, E p (f i) := by
  simp only [E,mul_sum];rw [sum_comm]

theorem mean_sum [Fintype J] (p : ℝ) (f : J → Bits ι → ℂ) :
    mean p (fun b => ∑ i, f i b) = ∑ i, mean p (f i) := by
  simp only [mean,mul_sum];rw [sum_comm]

theorem mean_add (p : ℝ) (f g : Bits ι → ℂ) :
    mean p (fun b => f b + g b) = mean p f + mean p g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_mul (p : ℝ) (a : ℂ) (f : Bits ι → ℂ) :
    mean p (fun b => a * f b) = a * mean p f := by
  simp only [mean,mul_sum,←mul_assoc,mul_comm _ a]

theorem mean_const (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) (a : ℂ) :
    mean p (fun _ : Bits ι => a) = a := by
  rw [mean,←sum_mul,←Complex.ofReal_sum,mass_sum,Complex.ofReal_one,one_mul]

theorem norm_mean (hp : Density p) (f : Bits ι → ℂ) :
    ‖mean p f‖ ≤ E p (fun b => ‖f b‖) := by
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun b _ => by simp [abs_of_nonneg (mass_pos hp b)]

theorem E_sq (hp : Density p) (f : Bits ι → ℝ) :
    (E p f)^2 ≤ E p (fun b => f b ^ 2) := by
  have h := E_mono hp (f:=fun b => 2 * E p f * f b)
    (g:=fun b => f b ^ 2 + (E p f)^2) (fun b => by nlinarith [sq_nonneg (f b - E p f)])
  rw [E_add,E_const,E_mul] at h
  linarith

theorem mean_sq (hp : Density p) (f : Bits ι → ℂ) :
    ‖mean p f‖^2 ≤ E p (fun b => ‖f b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_mean hp f) 2).trans (E_sq hp _)

def flipBit (i : ι) (b : Bits ι) := update b i (!(b i))
omit [Fintype ι] in
theorem invol (i : ι) : Involutive (flipBit i) := by
  intro b; simp [flipBit]

theorem mass_flip (i : ι) (b : Bits ι) :
    mass p b * prob p (!(b i)) = mass p (flipBit i b) * prob p (b i) := by
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => prob p (flipBit i b j)) (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, prob p (flipBit i b j) = ∏ j ∈ univ.erase i, prob p (b j) :=
    prod_congr rfl fun j hj => by rw [flipBit,update_of_ne (mem_erase.mp hj).1]
  rw [he,flipBit,update_self]; ring

def smooth (p : ℝ) (i : ι) (f : Bits ι → ℂ) (b : Bits ι) :=
  (p:ℂ)*f (update b i true) + (1-p:ℂ)*f (update b i false)

def jump (i : ι) (f : Bits ι → ℂ) (b : Bits ι) := f (update b i true) - f (update b i false)

theorem mean_smooth (p : ℝ) (i : ι) (f : Bits ι → ℂ) :
    mean p (smooth p i f) = mean p f := by
  have e : ∑ b, (mass p b:ℂ) * (prob p (!(b i)):ℂ) * f (flipBit i b) =
      ∑ b, (mass p b:ℂ) * (prob p (!(b i)):ℂ) * f b := by
    refine Fintype.sum_equiv (invol i).toPerm _ _ fun b => ?_
    change _ = (mass p (flipBit i b):ℂ) * (prob p (!(flipBit i b i)):ℂ) * f (flipBit i b)
    rw [←Complex.ofReal_mul,mass_flip,Complex.ofReal_mul]
    simp [flipBit]
  unfold mean
  refine (add_right_cancel (b:=∑ b, (mass p b:ℂ) * (prob p (!(b i)):ℂ) * f b) ?_)
  conv_rhs => rhs; rw [←e]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hb := update_eq_self i b
  unfold smooth flipBit prob
  cases h : b i <;> rw [h] at hb <;> simp [hb] <;> ring

theorem E_smooth (p : ℝ) (i : ι) (f : Bits ι → ℝ) :
    E p (fun b => p*f (update b i true) + (1-p)*f (update b i false)) = E p f := by
  apply Complex.ofReal_injective
  simpa only [mean,E,smooth,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_one] using mean_smooth p i (fun b => (f b:ℂ))

theorem ibp (p : ℝ) (i : ι) (f : Bits ι → ℂ) :
    mean p (fun b => bit p (b i)*f b) = (p*(1-p):ℂ)*mean p (jump i f) := by
  rw [←mean_smooth p i,←mean_mul]
  congr 1
  funext b
  simp only [smooth,jump,update_self,bit,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem sq_split (p : ℝ) (a b : ℂ) :
    p*‖a‖^2 + (1-p)*‖b‖^2 = ‖(p:ℂ)*a+(1-p:ℂ)*b‖^2 + p*(1-p)*‖a-b‖^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply];ring

theorem split_var (p : ℝ) (i : ι) (f : Bits ι → ℂ) :
    E p (fun b => ‖f b‖^2) = E p (fun b => ‖smooth p i f b‖^2) +
      p*(1-p)*E p (fun b => ‖jump i f b‖^2) := by
  rw [←E_smooth p i,←E_mul,←E_add]
  simp only [sq_split,smooth,jump]

theorem efron_stein (hp : Density p) (f : Bits ι → ℂ) :
    E p (fun b => ‖f b‖^2) ≤ ‖mean p f‖^2 +
      p*(1-p)*∑ i, E p (fun b => ‖jump i f b‖^2) := by
  have hpq := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  suffices ∀ s : Finset ι, (∀ a b : Bits ι, (∀ i ∈ s, a i = b i) → f a = f b) →
      E p (fun b => ‖f b‖^2) ≤ ‖mean p f‖^2 +
      p*(1-p)*∑ i ∈ s, E p (fun b => ‖jump i f b‖^2) from
    this univ (fun _ _ h => congrArg f (funext fun i => h i (mem_univ i)))
  intro s
  induction s using Finset.induction_on generalizing f with
  | empty =>
    intro h
    have e : f = fun _ => f (fun _ => false) := funext fun _ => h _ _ (by simp)
    rw [e,mean_const,E_const,sum_empty,mul_zero,add_zero]
  | @insert i s hi ih =>
    intro h
    have he (a b : Bits ι) (hab : ∀ i ∈ s, a i = b i) : smooth p i f a = smooth p i f b := by
      have hh (t : Bool) : f (update a i t) = f (update b i t) := by
        apply h
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simp
        have hn : j ≠ i := fun e => hi (e ▸ hj)
        rw [update_of_ne hn,update_of_ne hn,hab j hj]
      rw [smooth,smooth,hh,hh]
    have hi' := ih _ he
    rw [mean_smooth] at hi'
    rw [split_var p i f,sum_insert hi,mul_add,add_comm (p*_ * _),←add_assoc]
    refine add_le_add_left (hi'.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) hpq) _)) _
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    have heq : jump j (smooth p i f) = smooth p i (jump j f) := by
      funext b
      simp only [jump,smooth,update_comm hn]
      ring
    rw [heq,split_var p i (jump j f)]
    exact le_add_of_nonneg_right (mul_nonneg hpq (E_pos hp (fun _ => sq_nonneg _)))

end ManovaMoments
