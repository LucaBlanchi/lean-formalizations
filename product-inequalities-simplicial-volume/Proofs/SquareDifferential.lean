module

public import Proofs.SquareAverage

@[expose] public section

namespace ProductVolume.Singular

open Equiv Finset Chain Square
noncomputable section

variable {K : Family} {p q : ℕ}

def internal (f : Co K (p+1)) (g : Co K (q+1)) : Co K (p+q+1) :=
  Finsupp.linearCombination ℝ (fun z : K.obj (p+q+1) =>
    f (basis (K.res z (front p q))) * g (basis (K.res z (back p q))))

theorem internal_basis (f : Co K (p+1)) (g : Co K (q+1)) (z : K.obj (p+q+1)) :
    internal f g (basis z) =
    f (basis (K.res z (front p q))) * g (basis (K.res z (back p q))) := by
  unfold internal basis
  rw [Finsupp.linearCombination_single,one_smul]

theorem internal_d (f : Co K (p+1)) (g : Co K (q+1)) (x : K.obj (p+q+2)) :
    internal f g (bd K _ (basis x)) =
    f (bd K _ (basis (K.res x (bigLeft p q)))) *
      g (basis (K.res x (bigRight p q ∘ (0 : Fin (q+2)).succAbove))) +
      (-1:ℝ)^p * f (basis (K.res x (bigLeft p q ∘ (Fin.last (p+1)).succAbove))) *
      g (bd K _ (basis (K.res x (bigRight p q)))) := by
  let A (i : Fin (p+2)) := f (basis (K.res x (bigLeft p q ∘ i.succAbove)))
  let B (i : Fin (q+2)) := g (basis (K.res x (bigRight p q ∘ i.succAbove)))
  have a : f (bd K _ (basis (K.res x (bigLeft p q)))) =
      ∑ i : Fin (p+2), (-1:ℝ)^i.val * A i := by
    simp only [A,bd_basis,map_sum,map_smul,smul_eq_mul,K.compose]
  have b : g (bd K _ (basis (K.res x (bigRight p q)))) =
      ∑ i : Fin (q+2), (-1:ℝ)^i.val * B i := by
    simp only [B,bd_basis,map_sum,map_smul,smul_eq_mul,K.compose]
  rw [Fin.sum_univ_castSucc,Fin.val_last] at a
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul] at b
  rw [bd_basis,map_sum,sum_split p q]
  have e1 (i : Fin (p+1)) :
      internal f g ((-1:ℝ)^(early p q i).val • basis (K.res x (early p q i).succAbove)) =
      (-1:ℝ)^i.val * A i.castSucc * B 0 := by
    rw [map_smul,smul_eq_mul,internal_basis]
    simp only [K.compose,early_front,early_back,A,B,mul_assoc]
    rfl
  have e2 (j : Fin (q+1)) :
      internal f g ((-1:ℝ)^(late p q j).val • basis (K.res x (late p q j).succAbove)) =
      ((-1:ℝ)^p * A (Fin.last (p+1))) * ((-1:ℝ)^j.succ.val * B j.succ) := by
    rw [map_smul,smul_eq_mul,internal_basis]
    simp only [K.compose,late_front,late_back,A,B]
    rw [show (late p q j).val = p + j.succ.val by simp [late]; omega,pow_add]
    ring
  simp only [Fin.val_castSucc] at a
  simp_rw [e1,e2]
  rw [← sum_mul,← mul_sum,a,b,pow_succ]
  unfold A B
  ring

theorem internal_closed {f : Co K (p+1)} {g : Co K (q+1)} (hf : Closed f) (hg : Closed g) :
    Closed (internal f g) := by
  have E : (internal f g).comp (bd K _) = 0 := by
    apply lin_ext;intro z
    rw [LinearMap.comp_apply,internal_d,hf,hg,zero_mul,mul_zero,add_zero];rfl
  exact fun x => DFunLike.congr_fun E x

theorem internal_norm {f : Co K (p+1)} {g : Co K (q+1)} {u v : ℝ}
    (hf : BoundedBy f u) (hg : BoundedBy g v) :
    BoundedBy (internal f g) (u*v) := by
  intro z
  rw [internal_basis,abs_mul]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf (K.res z (front p q))))

theorem internal_alt {f : Co K (p+1)} {g : Co K (q+1)} (z : K.obj (p+q+1)) :
    alternating (internal f g) (basis z) = alternating (AW f g) (basis (z,z)) := by

  rw [AW_alt_cup,alternating,LinearMap.comp_apply,alt_basis,map_smul,map_sum,smul_eq_mul,
    cup,div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [map_smul,smul_eq_mul,internal_basis]
  simp only [K.compose,evaluate,sgn]
  ring

end
end ProductVolume.Singular
