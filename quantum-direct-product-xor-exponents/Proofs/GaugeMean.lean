module

public import Proofs.GaugeRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Projection onto the target label vector and conversion to a scalar estimate. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X J : Type} [Fintype X] [Fintype J] {k t : ℕ} {F : Vec X}
    {a b p q r : ℝ} {G : End X}

def mean (F : Vec X) (v : Vec (Word X k)) :=
  dot (masses F k) v / Fintype.card (Word X k)

theorem mean_ge [Nonempty X] {v : Vec (Word X k)}
    (h : ∀ w,a ≤ (∏ i,F (w i))*v w) : a ≤ mean F v := by
  rw [mean,le_div_iff₀ (by positivity)]
  have he := sum_le_sum (s:=univ) (fun w _ => h w)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at he
  exact he

theorem mean_row (v : Triple (Word X k)) (a : ℝ) :
    mean F (readPort (row a) v) + mean F (readPort (row (-a)) v) =
      2*mean F (v 0)+2*a^2*mean F (v 2) := by
  simp only [mean,read_row,add_right,scale_right]
  ring

omit [Fintype X] in
theorem tensor_unit (he : G 1 = p • (1:Vec X)) (k : ℕ) :
    tensor G k 1 = p^k • (1:Vec (Word X k)) := by
  have hh : masses (1:Vec X) k = 1 := by ext;simp [masses]
  rw [←hh];exact tensor_pure he k

theorem project [Nonempty X] (hf : ∀ x,F x*F x=1) (hs : self G)
    (hi : G 1 = p • (1:Vec X)) (he : G F = q • F)
    {v : Vec (Word X k)} (hv : norm2 (tensor G k v) ≤ r^t*norm2 (tensor G k 1)) :
    (q^k * mean F v)^2 ≤ r^t*(p^k)^2 := by
  let N := (Fintype.card (Word X k):ℝ)
  have hn : 0 < N := by unfold N;positivity
  have hu : norm2 (1:Vec (Word X k)) = N := by simp [norm2,dot,N]
  rw [tensor_unit hi,norm2_scale,hu] at hv
  have hx : dot (masses F k) (masses F k) = N := by
    unfold dot
    simp only [masses,Clock.sign_product hf,sum_const,card_univ,nsmul_eq_mul,mul_one];rfl
  have ht := dot_bound (masses F k) (tensor G k v)
  rw [hx,←tensor_self hs,tensor_pure he, dot_scale] at ht
  change (q^k * (dot (masses F k) v/N))^2 ≤ _
  rw [←mul_div_assoc,div_pow,div_le_iff₀ (by positivity)]
  exact ht.trans ((mul_le_mul_of_nonneg_left hv hn.le).trans (le_of_eq (by ring)))

theorem estimate [Nonempty X] (hf : ∀ x,F x*F x=1) (hs : self G)
    (hi : G 1 = p • (1:Vec X)) (he : G F = q • F)
    {v : Vec (Word X k)} (hv : norm2 (tensor G k v) ≤ r^t*norm2 (tensor G k 1))
    (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 ≤ r)
    (hr' : r ≤ Real.exp (2*a)) (h : p ≤ q * Real.exp (-b)) :
    |mean F v| ≤ Real.exp (t*a-k*b) := by
  have hh := project hf hs hi he hv
  have hl := mul_le_mul (pow_le_pow_left₀ hr hr' t)
    (pow_le_pow_left₀ (pow_nonneg hp k) (pow_le_pow_left₀ hp h k) 2)
    (sq_nonneg _) (by positivity)
  have ht : (q^k * mean F v)^2 ≤ (q^k * Real.exp (t*a-k*b))^2 := by
    refine hh.trans (hl.trans (le_of_eq ?_))
    rw [mul_pow,mul_pow,mul_pow,←Real.exp_nat_mul,←Real.exp_nat_mul,
      ←Real.exp_nat_mul,←Real.exp_nat_mul]
    push_cast
    rw [mul_left_comm,←Real.exp_add]
    congr 2;ring
  have hu := sq_le_sq.mp ht
  rw [abs_mul,abs_of_pos (by positivity : 0 < q^k*Real.exp (t*a-k*b)),abs_of_pos (by positivity)] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

theorem row_energy (a : ℝ) (u : Triple (Word X k))
    (h : test (fun _ : Unit => row a) (tensor G k) u ≤
      r^t*source (fun _ : Unit => row a) (tensor G k)) :
    norm2 (tensor G k (readPort (row a) u)) ≤ r^t*norm2 (tensor G k 1) := by
  simpa [test_row,source,row] using h

theorem all_energy (u : Triple (Word X k))
    (h : test basisVec (tensor G k) u ≤ r^t*source basisVec (tensor G k)) :
    norm2 (tensor G k (u 2)) ≤ r^t*norm2 (tensor G k 1) := by
  rw [test_all,source] at h
  have he : ∑ j : Port,(basisVec j 0)^2 = 1 := by norm_num [three,basisVec]
  rw [he,one_mul] at h
  exact (single_le_sum (f:=fun i => norm2 (tensor G k (u i))) (fun _ _ => dot_nonneg _)
    (mem_univ 2)).trans h

end DirectProduct.Bend
