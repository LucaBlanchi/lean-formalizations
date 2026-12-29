module

public import Proofs.Selective

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset Bar
open scoped Classical
noncomputable section

variable {B X : Type} {n : ℕ}

theorem face_zero (x : X) (t : Fin n → X) : face (prepend x t) 0 = t := by
  funext k
  simp [face]

theorem face_prep (x : X) (t : Fin (n+1) → X) (k : Fin (n+1)) :
    face (prepend x t) k.succ = prepend x (face t k) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [face]
  · simp [face]

theorem d_prep (f : C X (n+1)) (x : X) (t : Fin (n+1) → X) :
    d f (prepend x t) = f t - ∑ k, sign k * f (prepend x (face t k)) := by
  unfold d
  rw [Fin.sum_univ_succ,face_zero]
  simp [face_prep,sign,pow_succ,sub_eq_add_neg]

theorem d_twice (f : C X n) : d (d f) = 0 := by
  funext t
  change d (d f) t = 0
  have hh := cancel_faces (n := n) (fun u => f (t ∘ u))
  simpa only [smul_eq_mul,sign,d,face,Function.comp_assoc,mul_sum] using hh

theorem interchange_index (p : Fin (n+2) × Fin (n+1)) :
    (interchange p).1.succAbove (interchange p).2 = p.1 := by
  apply Fin.ext
  unfold interchange
  split <;> simp only [Fin.succAbove] <;> split_ifs <;>
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

variable [Group B] {i : I} {f : C B (n+3)} {t : Fin (n+3) → Q B}

/-- Reindex the double sum so the outsider is the first index. -/
theorem d_beta (i : I) (f : C B (n+3)) (t : Fin (n+3) → Q B) :
    d (beta i f) t = ∑ r, sign r * ∑ k, sign k *
      if inside i (face (face t r) k) then f (aligned i (t r) (face (face t r) k)) else 0 := by
  let P := Fin (n+3) × Fin (n+2)
  let F : P → ℝ := fun p => -(sign p.1 * sign p.2) * segment i f (face t p.1) p.2
  have h₁ : d (beta i f) t = ∑ p, F p := by
    rw [Fintype.sum_prod_type]
    simp only [d,beta,F,mul_neg,mul_sum,neg_mul,sum_neg_distrib,mul_assoc]
  let e : P ≃ P := Function.Involutive.toPerm interchange interchange_involutive
  rw [h₁, ← Equiv.sum_comp e F,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  let p : P := (r,k)
  have he : face (face t (interchange p).1) (interchange p).2 = face (face t r) k := by
    unfold face
    rw [Function.comp_assoc,interchange_face];rfl
  change F (interchange p) = _
  unfold F segment sign
  dsimp only [face] at he ⊢
  simp only [he,Function.comp_apply,interchange_index,interchange_sign,neg_neg,mul_assoc];rfl

theorem inside_shift (h : inside i t) (b : Bool) :
    ∃ a : B, ∀ k, pr i b (t k) = a * pr i true (t k) := by
  cases b
  · refine ⟨phase i (t 0),fun k => ?_⟩
    rw [(h 0 k).1]
    exact (phase_mul _ _).symm
  · exact ⟨1,by simp⟩

def invariant (f : C B n) := ∀ g t, f (fun k => g * t k) = f t

theorem other_zero (hn : 1 ≤ n) {a r : Fin (n+3)} (ha : alternating f) (h : inside i (face t a))
    (hr : r ≠ a) (k : Fin (n+2)) (hk : inside i (face (face t r) k)) :
    f (aligned i (t r) (face (face t r) k)) = 0 := by
  obtain ⟨x,hx⟩ := avoid [a,r,r.succAbove k] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
  obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq hx.2.1
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show x ≠ k from fun e => hx.2.2 (congrArg _ e))
  have he := (hk 0 j).1.trans (face_same h hx.1 hr).1
  by_contra hn
  have h₁ := ha.1 _ hn
  apply Fin.succ_ne_zero (0 : Fin (n+2))
  apply h₁
  unfold aligned
  rw [prep_succ,prep_zero,prep_zero,he,phase_mul]

end
end ZeroSeminorm.Diagonal
