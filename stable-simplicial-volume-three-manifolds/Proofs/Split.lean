module

public import Proofs.Maximal

@[expose] public section
open Matrix
namespace JSJLocal.Minors

variable {F I : Type*} [Fintype F] [DecidableEq F] {n J : ℕ}

def refineColor (c : F → Option (Fin n)) (t : F) (f : F) : Option (Fin (n+1)) :=
  if f = t then some 0 else (c f).map Fin.succ

def extend (B : Matrix I F ℤ) (c : F → Option (Fin n)) (t : F) : Matrix I (Fin (n+1)) ℤ :=
  Matrix.of (fun i => Fin.cons (B i t) ((B * paint c) i))

omit [Fintype F] in
theorem refineGood {c : F → Option (Fin n)} (g : Good J c) (t : F) :
    Good J (refineColor c t) := by
  rcases g with g|g
  · exact .inl g
  right
  intro f
  unfold refineColor; split
  · rfl
  · simpa using g f

theorem col0 (B : Matrix I F ℤ) (c : F → Option (Fin n)) (t : F) (i : I) :
    (B * paint (refineColor c t)) i 0 = B i t := by
  rw [mul_apply, Finset.sum_eq_single t]
  · simp [paint, refineColor,dot]
  · intro j _ hj
    cases e : c j <;> simp [paint,refineColor,dot,hj,e]
  · simp

theorem cols (B : Matrix I F ℤ) (c : F → Option (Fin n)) (t : F) (i : I) (j : Fin n) :
    (B * paint c) i j = (B * paint (refineColor c t)) i j.succ + B i t * dot (c t) j := by
  rw [mul_apply,mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase _ (fun k => B i k * paint (refineColor c t) k j.succ) (Finset.mem_univ t)]
  have he : ∑ k ∈ Finset.univ.erase t, B i k * paint c k j =
      ∑ k ∈ Finset.univ.erase t, B i k * paint (refineColor c t) k j.succ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have d := (Finset.mem_erase.mp hk).1
    cases e : c k <;> simp [paint,refineColor,dot,d,e]
  rw [he]
  have z : paint (refineColor c t) t j.succ = 0 := by
    simp [paint,refineColor,dot,Ne.symm (Fin.succ_ne_zero _)]
  rw [z,mul_zero,zero_add,add_comm]
  rfl

theorem split_det (B : Matrix I F ℤ) (s : Fin (n+1) → I)
    (c : F → Option (Fin n)) (t : F) :
    ((extend B c t).submatrix s id).det = (minor B s (refineColor c t)).det := by
  let M := minor B s (refineColor c t)
  cases e : c t with
  | none =>
    congr 1
    ext i j
    cases j using Fin.cases with
    | zero => simp [minor,extend,col0]
    | succ j =>
      simp only [submatrix_apply,minor,id_eq,extend,of_apply,Fin.cons_succ]
      rw [cols B c t]
      simp [e,dot]
  | some k =>
    rw [← M.det_updateCol_add_smul_self (Fin.succ_ne_zero k) 1]
    congr 1
    ext i j
    cases j using Fin.cases with
    | zero => simp [M,minor,extend,col0,Ne.symm (Fin.succ_ne_zero _)]
    | succ j =>
      simp only [updateCol_apply,M,submatrix_apply,minor,id_eq,extend,of_apply,Fin.cons_succ]
      rw [cols B c t]
      by_cases d : j=k
      · simp [d,e,dot,col0]
      · simp [d,e,dot,Ne.symm d]

omit [DecidableEq F] in
theorem border_apply (B : Matrix I F ℤ) (c : F → Option (Fin n)) (t : F)
    (i : I) : extend B c t i 0 = B i t := by simp [extend]

omit [DecidableEq F] in
theorem border_succ (B : Matrix I F ℤ) (c : F → Option (Fin n)) (t : F)
    (i : I) (j : Fin n) : extend B c t i j.succ = (B * paint c) i j := by simp [extend]

end JSJLocal.Minors
