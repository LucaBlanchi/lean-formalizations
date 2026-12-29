module

public import Proofs.ChainMap

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain
variable {K : Family} {k m n : ℕ}

abbrev Model (m : ℕ) := standard (Fin m)

def push (x : K.obj m) (n : ℕ) : C (Model m) n →ₗ[ℝ] C K n :=
  Chain.bind (fun f => basis (K.res x f))

@[simp] theorem push_basis (x : K.obj m) (f : Fin n → Fin m) :
    push (K := K) x n (basis f) = basis (K.res x f) := bind_basis _ _

theorem push_bd (x : K.obj m) (z : C (Model m) (n+1)) :
    bd K n (push (K := K) x (n+1) z) = push (K := K) x n (bd (Model m) n z) := by
  have h : (bd K n).comp (push (K := K) x (n+1)) =
      (push (K := K) x n).comp (bd (Model m) n) := by
    refine lin_ext ?_
    intro f
    change ((bd K n) (push (K := K) x _ (basis (f : Fin _ → Fin _)))) = _
    rw [push_basis,bd_basis,LinearMap.comp_apply,bd_basis,map_sum]
    exact sum_congr rfl fun i _ => by
      rw [K.compose,map_smul,push_basis]
  exact DFunLike.congr_fun h z

theorem push_push (x : K.obj k) (f : Fin m → Fin k) (z : C (Model m) n) :
    push (K := K) x n (push (K := Model k) f n z) =
    push (K := K) (K.res x f) n z := by
  have h : (push (K := K) x n).comp (push (K := Model k) f n) =
      push (K := K) (K.res x f) n := by
    refine lin_ext ?_
    intro g
    change push (K := K) x n (push (K := Model k) f n (basis (g : Fin n → Fin m))) = _
    rw [push_basis, push_basis, push_basis, K.compose]
  exact DFunLike.congr_fun h z

def cone (i : Fin m) (n : ℕ) : C (Model m) n →ₗ[ℝ] C (Model m) (n+1) :=
  Chain.bind (fun f => basis (Fin.cons i (f : Fin n → Fin m) : Fin (n+1) → Fin m))

theorem cone_basis (i : Fin m) (f : Fin n → Fin m) :
    cone i n (basis f) = basis (Fin.cons i f : Fin (n+1) → Fin m) := bind_basis _ _

theorem cone_zero (i : Fin m) (f : Fin (n+1) → Fin m) :
    (Fin.cons i f : Fin (n+2) → Fin m) ∘ (0 : Fin (n+2)).succAbove = f := by
  funext k
  simp

theorem cone_succ (i : Fin m) (f : Fin (n+1) → Fin m) (j : Fin (n+1)) :
    (Fin.cons i f : Fin (n+2) → Fin m) ∘ j.succ.succAbove =
      (Fin.cons i (f ∘ j.succAbove) : Fin (n+1) → Fin m) := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp
  · simp

theorem cone_bd (i : Fin m) (z : C (Model m) (n+1)) :
    bd (Model m) (n+1) (cone i (n+1) z) = z - cone i n (bd (Model m) n z) := by
  have h : (bd (Model m) (n+1)).comp (cone i (n+1)) =
      LinearMap.id - (cone i n).comp (bd (Model m) n) := by
    refine lin_ext ?_
    intro f
    change bd (Model m) (n+1) (cone i (n+1) (basis (f : Fin (n+1) → Fin m))) = _
    rw [cone_basis,bd_basis,Fin.sum_univ_succ,LinearMap.sub_apply,
      LinearMap.id_apply,LinearMap.comp_apply,bd_basis,map_sum]
    simp only [Model,standard,cone_zero,cone_succ,Fin.val_zero,pow_zero,one_smul,
      Fin.val_succ,pow_succ,mul_neg_one,neg_smul,map_smul,sum_neg_distrib,sub_eq_add_neg]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [cone_basis]
  exact DFunLike.congr_fun h z

end
end ProductVolume.Singular
