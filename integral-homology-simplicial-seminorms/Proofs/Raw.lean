module

public import Proofs.Faces

@[expose] public section

namespace ZeroSeminorm
namespace Raw

noncomputable section

open Chain

variable {X Y : Type*} {n : ℕ}

abbrev R (X : Type*) (n : ℕ) := Chain (Fin (n+1) → X)

def push (f : X → Y) (n : ℕ) : R X n →L[ℝ] R Y n :=
  extend (fun x => basis (f ∘ x)) 1 (fun _ => (norm_basis _).le)

@[simp] theorem push_basis (f : X → Y) (x : Fin (n+1) → X) :
    push f n (basis x) = basis (f ∘ x) := extend_basis _ _ _ _

def cons (p : X) (x : Fin (n+1) → X) : Fin (n+2) → X := Fin.cons p x

def cone (p : X) (n : ℕ) : R X n →L[ℝ] R X (n+1) :=
  extend (fun x => basis (cons p x)) 1 (fun _ => (norm_basis _).le)

@[simp] theorem cone_basis (p : X) (x : Fin (n+1) → X) :
    cone p n (basis x) = basis (cons p x) := extend_basis _ _ _ _

theorem cone_bound (p : X) (x : R X n) : ‖cone p n x‖ ≤ ‖x‖ := by
  have hh : ∀ a, ‖(cone p n).toLinearMap (basis a)‖ ≤ 1 := by
    intro a
    rw [ContinuousLinearMap.coe_coe,cone_basis,norm_basis]
  simpa only [one_mul,ContinuousLinearMap.coe_coe] using Chain.bound hh x

theorem cone_push (f : X → Y) (p : X) (x : R X n) :
    push f (n+1) (cone p n x) = cone (f p) n (push f n x) := by
  have he : (push f (n+1)).comp (cone p n) = (cone (f p) n).comp (push f n) := by
    apply Chain.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply,cone_basis,push_basis]
    congr 1
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [cons]
  exact DFunLike.congr_fun he x

def bd (X : Type*) (n : ℕ) : R X (n+1) →L[ℝ] R X n :=
  extend (fun x : Fin (n+2) → X => ∑ i : Fin (n+2), (-1:ℝ)^i.val • basis (x ∘ i.succAbove))
    (n+2) (fun _ => (norm_sum_le _ _).trans (by simp [norm_smul,norm_pow]))

theorem bd_basis (x : Fin (n+2) → X) : bd X n (basis x) =
    ∑ i : Fin (n+2), (-1:ℝ)^i.val • basis (x ∘ i.succAbove) := extend_basis _ _ _ _

theorem bd_bd (x : R X (n+2)) : bd X n (bd X (n+1) x) = 0 := by
  have h : (bd X n).comp (bd X (n+1)) = 0 := by
    apply Chain.ext
    intro y
    rw [ContinuousLinearMap.comp_apply,bd_basis,map_sum]
    simp only [map_smul,bd_basis,Finset.smul_sum,zero_apply]
    exact Bar.cancel_faces (n := n+1) (fun a => basis (y ∘ a))
  exact DFunLike.congr_fun h x

theorem bd_push (f : X → Y) (x : R X (n+1)) :
    bd Y n (push f (n+1) x) = push f n (bd X n x) := by
  have he : (bd Y n).comp (push f (n+1)) = (push f n).comp (bd X n) := by
    apply Chain.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply,push_basis,bd_basis,map_sum,map_smul]
    rfl
  exact DFunLike.congr_fun he x

theorem cons_face (p : X) (x : Fin (n+2) → X) (i : Fin (n+2)) :
    cons p x ∘ i.succ.succAbove = cons p (x ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [cons,Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
  · simp [cons,Fin.succ_succAbove_succ]

theorem bd_cone (p : X) (x : R X (n+1)) :
    bd X (n+1) (cone p (n+1) x) = x - cone p n (bd X n x) := by
  have he : (bd X (n+1)).comp (cone p (n+1)) =
      ContinuousLinearMap.id ℝ _ - (cone p n).comp (bd X n) := by
    apply Chain.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply,cone_basis,sub_apply,ContinuousLinearMap.id_apply,
      bd_basis,map_sum,map_smul]
    rw [Fin.sum_univ_succ]
    have h : cons p a ∘ (0 : Fin (n+3)).succAbove = a :=
      funext (fun j => by simp [cons])
    simp only [h,cons_face,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,
      mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  exact DFunLike.congr_fun he x

theorem bd_cone_zero (p : X) (x : Fin 1 → X) :
    bd X 0 (cone p 0 (basis x)) = basis x - basis (fun _ => p) := by
  have h : cons p x ∘ (0 : Fin 2).succAbove = x := funext (fun j => by simp [cons])
  have h' : cons p x ∘ (1 : Fin 2).succAbove = fun _ => p := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj]
    rfl
  rw [cone_basis,bd_basis,Fin.sum_univ_two,h,h']
  simp [sub_eq_add_neg]

end
end Raw
end ZeroSeminorm
