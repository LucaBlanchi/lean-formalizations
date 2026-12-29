module

public import Proofs.Linear
import Mathlib.Tactic.Linarith

/-! Reflection queries, changes of basis and parallel merging of disjoint sectors. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Oracle
open Finset
open scoped Classical

variable {W A : Type} [Fintype W] [Fintype A] (P Q : Oracle A W)

def idle (A W : Type) [Fintype W] : Oracle A W where
  part := fun _ => 0
  adj := by simp
  idem := by simp
  disjoint := by simp

@[simp] theorem idle_step (x : Cube A) (v : Vec W) : (idle A W).step x v = v := by
  simp [step,idle]

theorem projected (x : Cube A) (i : A) (v : Vec W) :
    P.part i (P.step x v) = sign (x i) • (P.part i v) := by
  rw [step,map_add,map_sum,sum_eq_single i]
  · rw [map_smul,P.idem,sub_smul,one_smul,add_sub_cancel]
  · intro j _ hj
    rw [map_smul,P.disjoint i j hj.symm,smul_zero]
  · simp

theorem step_adj (x : Cube A) (u v : Vec W) : inner (P.step x u) v = inner u (P.step x v) := by
  simp only [step,add_left,add_right,sum_left,sum_right,scale_left,scale_right,P.adj]

@[simp] theorem twice (x : Cube A) (v : Vec W) : P.step x (P.step x v) = v := by
  rw [step]
  simp only [P.projected]
  rw [step,add_assoc,← sum_add_distrib]
  suffices ∀ i, (sign (x i)-1) • P.part i v + (sign (x i)-1) • sign (x i) • P.part i v = 0 by
    simp [this]
  intro i
  rw [smul_smul,← add_smul]
  have e : sign (x i)-1+(sign (x i)-1)*sign (x i)=0 := by
    cases x i <;>norm_num
  rw [e,zero_smul]

def gate (x : Cube A) : Gate W where
  act :=
    { toFun := P.step x
      map_add' := by
        intro u v
        simp only [step,map_add,smul_add,sum_add_distrib]
        abel
      map_smul' := by
        intro c v
        simp only [step,map_smul,smul_add,Finset.smul_sum,RingHom.id_apply]
        exact congrArg (_+·) (sum_congr rfl fun i _ => smul_comm _ _ _) }
  preserve u v := by
    change inner (P.step x u) (P.step x v) = _
    rw [P.step_adj,P.twice]

def rotate (G : Gate W) : Oracle A W where
  part i := G.act.comp ((P.part i).comp G.reverse.act)
  adj i u v := by
    simp only [LinearMap.comp_apply]
    rw [G.adjoint,P.adj,symm u,G.adjoint,symm]
  idem i u := by simp [P.idem]
  disjoint i j h u := by simp [P.disjoint _ _ h]

theorem rotate_step (G : Gate W) (x : Cube A) (v : Vec W) :
    (P.rotate G).step x (G.act v) = G.act (P.step x v) := by
  simp [step,rotate,map_sum]

abbrev apart (P Q : Oracle A W) := ∀ i j v, P.part i (Q.part j v) = 0

omit [Fintype A] in
theorem apart.flip {P Q : Oracle A W} (h : apart P Q) : apart Q P := by
  intro i j v
  apply ext_inner
  intro u
  rw [Q.adj,P.adj,h,zero_left,zero_right]

def join (h : apart P Q) : Oracle A W where
  part i := P.part i + Q.part i
  adj i u v := by simp [P.adj,Q.adj]
  idem i v := by simp [P.idem,Q.idem,h,h.flip]
  disjoint i j he v := by simp [P.disjoint _ _ he,Q.disjoint _ _ he,h,h.flip]

theorem join_step (h : apart P Q) (x : Cube A) (v : Vec W) :
    (P.join Q h).step x v = P.step x (Q.step x v) := by
  simp only [step,join,LinearMap.add_apply,map_add,map_sum,map_smul,h,smul_zero,
    sum_const_zero,add_zero,smul_add,sum_add_distrib]
  abel

theorem merge (R : Oracle A W) (he : ∀ i, R.part i = P.part i + Q.part i)
    (h : apart P Q) (x : Cube A) (v : Vec W) :
    R.step x v = P.step x (Q.step x v) := by
  rw [← join_step P Q h]
  simp [step,he,join]

end ParityComposition.Oracle
