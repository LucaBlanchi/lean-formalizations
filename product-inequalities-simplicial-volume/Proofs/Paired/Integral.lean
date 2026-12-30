module
public import Proofs.Paired.Cone

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset Chain
variable {K : Family} {n : ℕ} {I : Type*} [Fintype I]

def listChain (a : I → K.obj (n+1)) (e w : I → ℝ) : C K (n+1) :=
  ∑ i, (w i * e i) • basis (a i)

def face (a : I → K.obj (n+1)) (t : I × Fin (n+1)) : K.obj n :=
  K.res (a t.1) t.2.succAbove

def orientation (e : I → ℝ) (t : I × Fin (n+1)) : ℝ :=
  e t.1 * (-1:ℝ)^t.2.val

omit [Fintype I] in
lemma signs (e : I → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (t : I × Fin (n+1)) :
    orientation e t = 1 ∨ orientation e t = -1 := by
  have hn : (-1:ℝ)^t.2.val = 1 ∨ (-1:ℝ)^t.2.val = -1 := neg_one_pow_eq_or ℝ _
  unfold orientation
  rcases he t.1 with h|h <;> rcases hn with h'|h' <;> simp [h,h']

lemma boundary (a : I → K.obj (n+1)) (e w : I → ℝ) (b : K.obj n) :
    Finsupp.toFun (bd K n (listChain (K := K) a e w)) b =
      ∑ t : I × Fin (n+1), if face (K := K) a t = b then w t.1 * orientation e t else 0 := by
  let L : Chain (K.obj n) →ₗ[ℝ] ℝ := Finsupp.lapply b
  have hh (i : K.obj n) : L (basis i) = if i = b then 1 else 0 := by
    change (Finsupp.single i (1:ℝ)) b = _
    rw [Finsupp.single_apply]
  change L (bd K n _) = _
  rw [Fintype.sum_prod_type]
  simp only [listChain,map_sum,map_smul,bd_basis,hh,smul_eq_mul,face,orientation,
    mul_sum,mul_ite,mul_one,mul_zero,mul_assoc]
  rfl

lemma integral_cycle (a : I → K.obj (n+1)) (e w : I → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (h : bd K n (listChain (K := K) a e w) = 0) (f : ℝ →+ ℝ) :
    bd K n (listChain (K := K) a e (fun i => f (w i))) = 0 := by
  apply Finsupp.ext
  intro b
  have g : Finsupp.toFun (bd K n (listChain (K := K) a e w)) b = 0 := by rw [h]; rfl
  rw [boundary] at g
  apply_fun f at g
  rw [map_sum,map_zero] at g
  change Finsupp.toFun (bd K n (listChain (K := K) a e (fun i => f (w i)))) b = 0
  rw [boundary]
  refine Eq.trans (sum_congr rfl ?_) g
  intro t _
  split
  case isFalse => exact (map_zero f).symm
  rcases signs e he t with h'|h' <;> simp [h']

end ProductVolume.Singular.Paired
