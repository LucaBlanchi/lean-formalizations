module

public import Proofs.MomentDual
import Mathlib.Tactic.Linarith

/-! Factor quadratic metrics and extend their transitions by zero. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Moment
open Finset
open scoped Classical
variable {A X : Type} [Fintype X] {t : ℕ}

def polar (i j : X) : Kernel X := fun a b => (basis i a * basis j b + basis j a * basis i b)/2

theorem reconstruction (v : Vec X) :
    ∑ i,∑ j,(v i * v j) • polar i j = ray v := by
  ext a b
  simp [Finset.sum_apply,polar,basis,ray,div_eq_mul_inv,mul_add,add_mul,sum_add_distrib]
  ring

theorem root (P : Form X) (h : ∀ v,0 ≤ P (ray v)) :
    ∃ B : Op X,∀ v,inner (B v) (B v) = P (ray v) := by
  let H : Kernel X := fun i j => P (polar i j)
  have he (v : Vec X) : ∑ i,∑ j,v i * H i j * v j = P (ray v) := by
    rw [← reconstruction v]
    simp only [map_sum,map_smul,smul_eq_mul,H]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hh : psd H := by
    refine ⟨fun i j => congrArg P ?_,fun v => (he v).symm ▸ h v⟩
    ext; simp [polar,add_comm]
  obtain ⟨u,hu⟩ := factor hh
  let B : Op X :=
    { toFun := fun v => ∑ i,v i • u i
      map_add' := by intros;simp [add_smul,sum_add_distrib]
      map_smul' := by intros;simp [Finset.smul_sum,mul_smul] }
  refine ⟨B,fun v => ?_⟩
  rw [← he,←hu]
  simp only [B,LinearMap.coe_mk,AddHom.coe_mk,sum_left,sum_right,scale_left,scale_right,gram,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm (u j) (u i)];ring

theorem shrink (B C : Op X) (h : ∀ v,inner (C v) (C v) ≤ inner (B v) (B v)) :
    ∃ D : Op X,(∀ v,inner (D v) (D v) ≤ inner v v) ∧ ∀ v,D (B v) = C v := by
  let S := LinearMap.range B
  choose f hf using fun v => show ∃ u,B u = proj S v from proj_mem S v
  have uniq {u v} (he : B u = B v) : C u = C v := by
    have hu := h (u-v)
    rw [map_sub B,he,sub_self,zero_left] at hu
    exact sub_eq_zero.mp ((map_sub C u v).symm.trans (definite (le_antisymm hu (pos _))))
  let D : Op X :=
    { toFun := fun v => C (f v)
      map_add' := by
        intro u v
        rw [←map_add]
        apply uniq
        rw [hf,map_add,map_add,hf,hf]
      map_smul' := by
        intro c v
        rw [RingHom.id_apply,←map_smul]
        apply uniq
        rw [hf,map_smul,map_smul,hf] }
  refine ⟨D,fun v => (h (f v)).trans ?_,fun v => uniq ((hf _).trans (proj_fixed (S:=S) ⟨_,rfl⟩))⟩
  rw [hf]
  have hh := pos (v-proj S v)
  have e := proj_test (proj_mem S v) v
  rw [sub_left,sub_right,sub_right,symm v (proj S v),← e] at hh
  linarith

theorem metrics.positive {P : Fin (t+1) → Form (Cube A)} (h : metrics P) (j : Fin (t+1)) :
    ∀ v,0 ≤ P j (ray v) := by
  induction j using Fin.reverseInduction with
  | last => exact h.1
  | cast j ih =>
    intro v
    exact (ih (twist none v)).trans (h.2 j none v)

theorem metrics.factorize [Fintype A] {P : Fin (t+1) → Form (Cube A)} (h : metrics P) :
    ∃ (B : Fin (t+1) → Op (Cube A)) (D : Fin t → Option A → Op (Cube A)),
      (∀ j v,inner (B j v) (B j v) = P j (ray v)) ∧ (∀ j,contractive (D j)) ∧
        ∀ j : Fin t,∀ i v,D j i (B j.castSucc v) = B j.succ (twist i v) := by
  choose B hb using fun j => root _ (h.positive j)
  choose D hd he using fun (j : Fin t) i =>
    shrink (B j.castSucc) ((B j.succ).comp (twist i)) (by
      intro v;rw [LinearMap.comp_apply,hb,hb];exact h.2 j i v)
  exact ⟨B,D,hb,hd,he⟩

end ParityComposition.Moment
