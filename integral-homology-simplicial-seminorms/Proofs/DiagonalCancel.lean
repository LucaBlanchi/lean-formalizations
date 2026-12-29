module

public import Proofs.Periphery

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {B : Type} [Group B] {n : ℕ}
    {i : I} {f : C B (n+3)} {t : Fin (n+3) → Q B}

omit [Group B] in
theorem difference (hc : d f = 0) (a b : B) (v : Fin (n+2) → B) :
    ∑ k, sign k * f (prepend a (prepend b (face v k))) =
      f (prepend a v) - f (prepend b v) := by
  have hh : d f (prepend a (prepend b v)) = 0 := congrFun hc _
  rw [d_prep,Fin.sum_univ_succ,face_zero] at hh
  simp [face_prep,sign,pow_succ] at hh
  unfold sign
  linarith

theorem scaled_right (h : inside i t) (hi : invariant f) :
    f (pr i false ∘ t) = f (pr i true ∘ t) := by
  obtain ⟨a,ha⟩ := inside_shift h false
  rw [show pr i false ∘ t = fun k => a * (pr i true ∘ t) k from funext ha]
  exact hi _ _

theorem adjusted {w : Fin (n+2) → Q B} (h : inside i w) (hi : invariant f) (o : Q B) :
    f (prepend (phase i (w 0) * o i true) (pr i false ∘ w)) =
      f (prepend (o i true) (pr i true ∘ w)) := by
  have he : prepend (phase i (w 0) * o i true) (pr i false ∘ w) =
      fun k => phase i (w 0) * prepend (o i true) (pr i true ∘ w) k := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    rw [prep_succ,prep_succ,Function.comp_apply,Function.comp_apply,(h 0 j).1]
    exact (phase_mul i _).symm
  rw [he,hi]

theorem cancel (hn : 1 ≤ n) (ha : alternating f) (hi : invariant f)
    (hc : d f = 0) (a : Fin (n+3)) (h : inside i (face t a)) :
    d (beta i f) t = raw i f t := by
  rw [d_beta,sum_eq_single a]
  · have hh (k : Fin (n+2)) :
        (if inside i (face (face t a) k) then f (aligned i (t a) (face (face t a) k)) else 0) =
        f (prepend (t a i false) (prepend (phase i (face t a 0) * t a i true)
          (face (pr i false ∘ (face t a)) k))) := by
      rw [ite_eq_left (h.face k)]
      unfold aligned
      rw [show phase i (face (face t a) k 0) = phase i (face t a 0) from
        (h (k.succAbove 0) 0).1]
      rfl
    simp only [hh,difference hc,adjusted h hi]
    unfold raw
    rw [ha.2 (pr i false ∘ t) a,ha.2 (pr i true ∘ t) a,mul_sub]
    rfl
  · intro r _ hr
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun k _ => ?_
    split
    · exact mul_eq_zero_of_right _ (other_zero hn ha h hr k (by assumption))
    · exact mul_zero _
  · simp

theorem peripheral (hn : 1 ≤ n) (ha : alternating f) (hi : invariant f)
    (hc : d f = 0) (a : Fin (n+3)) (h : inside i (face t a)) :
    corrected f t = 0 := by
  unfold corrected
  apply div_eq_zero_iff.mpr
  left
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    exact (cancel hn ha hi hc _ h).symm
  obtain ⟨x,y,hx,hy,hxy⟩ := avoid_two [a] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rw [blocks_raw ha (face_same h hx hy) hxy he]
  exact (sum_eq_zero (fun k _ => mul_eq_zero_of_right _ (blocks_other hn ha h he))).symm

end
end ZeroSeminorm.Diagonal
