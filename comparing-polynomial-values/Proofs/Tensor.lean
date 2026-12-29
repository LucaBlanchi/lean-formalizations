module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Proofs.Test

@[expose] public noncomputable section

open Finset
namespace PolyPowers

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

def product (n : ℕ) (u : I → ℤ) (x : Fin n → I) := ∏ i, u (x i)

omit [Fintype I] in
lemma product_nonneg {u : I → ℤ} (nn : ∀ i, 0 ≤ u i) (x : Fin n → I) :
    0 ≤ product n u x := prod_nonneg (fun _ _ => nn _)

lemma total_pos {u : I → ℤ} (h : 0 < total u) : 0 < total (product n u) := by
  change 0 < ∑ x : Fin n → I, ∏ i, u (x i)
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => u i)]
  exact prod_pos (fun _ _ => h)

lemma avg.prod (w : I → ℤ) (f : Fin n → I → ℤ) :
    avg (product n w) (fun x => ∏ i, f i (x i)) = ∏ i, avg w (f i) := by
  simp only [avg,product,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => w j * f i j)).symm

lemma avg.mono {w f g : I → ℤ} (hw : ∀ i, 0 ≤ w i) (e : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (e i) (hw i))

lemma avg.sum (w : I → ℤ) (f : J → I → ℤ) :
    avg w (fun x => ∑ i, f i x) = ∑ i, avg w (f i) := by
  unfold avg
  simp only [mul_sum]
  exact sum_comm

lemma avg.smul (w f : I → ℤ) (a : ℤ) : avg w (fun x => a * f x) = a * avg w f := by
  simp only [avg,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

lemma avg.sub (w f g : I → ℤ) : avg w (fun x => f x - g x) = avg w f - avg w g := by
  simp [avg,mul_sub,sum_sub_distrib]

lemma avg.const (w : I → ℤ) (a : ℤ) : avg w (fun _ => a) = total w * a := (sum_mul _ _ _).symm

lemma avg.zero_at (u f : I → ℤ) (i : Fin n) (h : avg u f = 0)
    (j : Fin n) (e : i ≠ j) (g : I → ℤ) :
    avg (product n u) (fun x => f (x i) * g (x j)) = 0 := by
  let v (k : Fin n) (z : I) := (if i = k then f z else 1) * (if j = k then g z else 1)
  have he (x : Fin n → I) : f (x i) * g (x j) = ∏ k, v k (x k) := by
    unfold v
    rw [prod_mul_distrib,Fintype.prod_ite_eq,Fintype.prod_ite_eq]
  simp_rw [he]
  rw [avg.prod u v]
  exact prod_eq_zero (mem_univ i) (by simpa [v,e.symm] using h)

lemma avg.compare {u f : I → ℤ} (nn : ∀ i, 0 ≤ u i) (h : total u ≤ avg u f)
    (i : Fin n) : total (product n u) ≤ avg (product n u) (fun x => f (x i)) := by
  let v (k : Fin n) (z : I) := if i = k then f z else 1
  have he (x : Fin n → I) : f (x i) = ∏ k, v k (x k) := (Fintype.prod_ite_eq i (fun k => f (x k))).symm
  have hd : total (product n u) = ∏ _ : Fin n, total u :=
    (Fintype.prod_sum (fun (_ : Fin n) i => u i)).symm
  rw [show (fun x : Fin n → I => f (x i)) = (fun x => ∏ k, v k (x k)) from funext he,avg.prod,hd]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun j _ => nn j)
  intro k _
  by_cases e : i = k
  · simpa [v,e,total] using h
  simp [v,e,avg.const,total]

lemma avg.bound {u f : I → ℤ} (nn : ∀ i, 0 ≤ u i) (h : avg u f = 0)
    {M : ℤ} (e : ∀ i, (f i)^2 ≤ M) :
    avg (product n u) (fun x => (∑ i, f (x i)) ^ 2) ≤ (n:ℤ)*total (product n u)*M := by
  let w := product n u
  have nnw : ∀ x, 0 ≤ w x := product_nonneg nn
  have expand (x : Fin n → I) : (∑ i, f (x i))^2 = ∑ i, ∑ j, f (x i)*f (x j) := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  rw [show (fun x : Fin n → I => (∑ i, f (x i))^2) = _ from funext expand,
    avg.sum w (fun i x => ∑ j, f (x i)*f (x j))]
  calc
    _ ≤ ∑ _ : Fin n, total w * M := by
      apply sum_le_sum
      intro i _
      rw [avg.sum w (fun j x => f (x i)*f (x j)),
        sum_eq_single i (fun j _ neq => avg.zero_at u f i h j neq.symm f) (by simp),
        ← avg.const]
      exact avg.mono nnw (fun x => by simpa [sq] using e (x i))
    _ = _ := by simp [w,mul_assoc]

lemma avg.large {u : I → ℤ} (nn : ∀ i, 0 ≤ u i) (f : Fin n → I → ℤ)
    (h : ∀ i, total u ≤ avg u (f i)) :
    total (product n u) * (n:ℤ)^2 ≤ avg (product n u) (fun x => (∑ i, f i (x i))^2) := by
  let w := product n u
  let t (x : Fin n → I) := ∑ i, f i (x i)
  have lower : (n:ℤ) * total w ≤ avg w t := by
    unfold t
    rw [avg.sum w (fun i x => f i (x i))]
    simpa [w] using sum_le_sum (s := univ) (fun i _ => avg.compare nn (h i) i)
  have point (x) : 2*(n:ℤ)*t x - (n:ℤ)^2 ≤ (t x)^2 := by nlinarith [sq_nonneg (t x - n)]
  have l := avg.mono (show ∀ x, 0 ≤ w x from product_nonneg nn) point
  rw [avg.sub w (fun x => 2*(n:ℤ)*t x) (fun _ => (n:ℤ)^2),avg.smul,avg.const] at l
  change total w * (n:ℤ)^2 ≤ avg w (fun x => (t x)^2)
  linarith [mul_le_mul_of_nonneg_left lower (show 0 ≤ (n:ℤ) by positivity)]

end PolyPowers
