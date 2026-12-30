module

public import Proofs.Coupon
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public noncomputable section

namespace Cheeger.Speed
open Finset Classical

theorem words_prob {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] {w : List α} {n : ℕ}
    (h : w.length = n) :
    (words α n).avg (fun u => if u = w then (1:ℝ) else 0) = 1/(Fintype.card α:ℝ)^n := by
  subst n
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    rw [List.length_cons,Trial.runs_succ]
    have eq (b : α) : (words α w.length).avg (fun u => if b::u = a::w then (1:ℝ) else 0) =
        if b = a then 1/(Fintype.card α:ℝ)^w.length else 0 := by
      by_cases e : b = a
      · simpa only [e,List.cons.injEq,true_and,ite_true] using ih
      simp [e]
    simp only [eq]
    rw [Trial.avg_uniform,Fintype.sum_ite_eq',div_div,pow_succ]

namespace Street

def specials (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) := (univ : Finset (Fin n → C)).image (fun f => coupon (List.ofFn f))
variable {C : Type} [Fintype C] [DecidableEq C]
lemma specials_mem {n : ℕ} {u} (h : u ∈ specials C n) :
    ∃ w, w.length = n ∧ u = coupon w := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact ⟨_,List.length_ofFn,rfl⟩

lemma specials_prob (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) :
    (words (Token C) (2*n+3)).avg (fun u => if u ∈ specials C n then (1:ℝ) else 0)
      = (Fintype.card C:ℝ)^n/(Fintype.card (Token C):ℝ)^(2*n+3) := by
  have eq (u : List (Token C)) : (if u ∈ specials C n then (1:ℝ) else 0) =
      ∑ v ∈ specials C n, if u = v then (1:ℝ) else 0 := by simp
  simp only [eq,Trial.avg_sum]
  have lem (v) (h : v ∈ specials C n) :
      (words (Token C) (2*n+3)).avg (fun u => if u = v then (1:ℝ) else 0)
        = 1/(Fintype.card (Token C):ℝ)^(2*n+3) := by
    obtain ⟨w,e,rfl⟩ := specials_mem h
    exact words_prob (by rw [coupon_length,e])
  rw [sum_congr rfl lem,sum_const,nsmul_eq_mul,specials,card_image_of_injective _
    (show Function.Injective (fun f : Fin n → C => coupon (List.ofFn f)) from
      coupon_inj.comp List.ofFn_injective)]
  simp [div_eq_mul_inv]

variable [Lane C]

def Bad (R T : Rules C) (u : List (Token C)) :=
  ∃ v, v.length ≤ u.length ∧ val (letter T) u = val (letter T) v ∧
    val (letter R) u ≠ val (letter R) v

def charge (R T : Rules C) (k : ℕ) :=
  (words (Token C) k).avg (fun u => if Bad R T u then (k:ℝ)+4 else 0)

private lemma poly (k : ℕ) :
    (k+4:ℝ) * (4*k+1) * (64^2*(1+2*(64-1)/33))^k ≤ 1600*22000^k := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/20 by norm_num) k
  calc
    _ ≤ ((20:ℝ)*(1+1/20)^k) * (80*(1+1/20)^k) * (64^2*(1+2*(64-1)/33))^k := by
      gcongr <;> linarith
    _ = 1600*((1+1/20)*(1+1/20)*(64^2*(1+2*(64-1)/33)))^k := by
      simp only [mul_pow]; ring
    _ ≤ _ := by gcongr; norm_num

theorem charge_one (R : Policy) (w : List Color) (k : ℕ) :
    charge R (insert w R) k ≤ 1600*(1/64^6)^w.length * 22000^k := by
  let I := Icc (-(2*(k:ℤ))) (2*k)
  let f (u) (h : ℤ) := (64:ℝ)^count h w 1 u
  let a := (k+4:ℝ)*(1/64^6)^w.length * 64^(2*k)
  have bd (u : List Letter) (hu : u.length = k) :
      (if Bad R (insert w R) u then (k:ℝ)+4 else 0) ≤ a * ∑ h ∈ I, f u h := by
    have pos (h) (_ : h ∈ I) : 0 ≤ f u h := by unfold f; positivity
    have pa : 0 ≤ a := by unfold a; positivity
    split
    next bad =>
      obtain ⟨v,hv,s,d⟩ := bad
      obtain ⟨z,t,r,h,hi,hb⟩ := single hv s d
      have ez : z = w := (Set.mem_insert_iff.mp t).resolve_right r
      subst z
      rw [hu] at hi hb
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum pos hi) pa)
      unfold a f
      rw [mul_assoc,← pow_add,div_pow,one_pow,← pow_mul,mul_assoc,one_div,
        inv_mul_eq_div]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr
        (pow_le_pow_right₀ (by norm_num) hb))
    exact mul_nonneg pa (sum_nonneg pos)
  refine ((Trial.runs_length _ k).mono bd).trans ?_
  have card : I.card = 4*k+1 := by rw [Int.card_Icc]; omega
  unfold f a
  rw [Trial.avg_mul,Trial.avg_sum]
  simp only [count_mgf,sum_const,card,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  convert mul_le_mul_of_nonneg_right (poly k) (show (0:ℝ) ≤ (1/64^6)^w.length by positivity)
    using 1 <;> (try simp only [pow_mul,mul_pow]) <;> ring

theorem charge_tail (R T : Policy) (n k : ℕ)
    (ht : ∀ w ∈ T, w ∉ R → n ≤ w.length) :
    charge R T k ≤ 1600*(1/2)^n * 22000^k := by
  apply (Trial.runs_length _ k).upper
  intro u hu
  split
  next bad =>
    obtain ⟨v,hv,s,d⟩ := bad
    obtain ⟨w,t,r,h,_,hb⟩ := single hv s d
    have nk : n ≤ k := by have := ht w t r; have := count_le h w 1 u; omega
    calc
      _ ≤ (k+4:ℝ)*(4*k+1) := by nlinarith
      _ ≤ 1600 * 22000^k / 2^k := by
        rw [le_div_iff₀ (by positivity)]
        refine le_trans ?_ (poly k)
        gcongr; norm_num
      _ = 1600*(1/2)^k * 22000^k := by rw [div_pow]; ring
      _ ≤ _ := by
        gcongr 1600 * ?_ * _
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) nk
  positivity

end Street
end Cheeger.Speed
