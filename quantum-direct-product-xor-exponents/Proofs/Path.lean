module

public import Proofs.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A measurement of the adjacency operator on a weighted history state. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers Clock
open scoped Classical
variable {I : Type} [Fintype I] {N L : ℕ}

def edge (i j : Fin N) : ℝ := if i.val+1=j.val ∨ j.val+1=i.val then 1/2 else 0

def path (N : ℕ) (I : Type) : End (Fin N × I) where
  toFun v i := ∑ j,edge i.1 j * v (j,i.2)
  map_add' u v := by ext;simp [mul_add,sum_add_distrib]
  map_smul' c v := by ext;simp [mul_sum,mul_left_comm]

theorem path_self : self (path N I) := by
  intro u v
  rw [dot,dot,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun x _ => ?_
  simp only [path,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show edge j i = edge i j by simp [edge,or_comm]]
  ring

def line (v : Vec (Fin N × I)) (i : Fin N) : Vec I := fun x => v (i,x)

theorem dot_lines (u v : Vec (Fin N × I)) :
    dot u v = ∑ i,dot (line u i) (line v i) := by rw [dot,Fintype.sum_prod_type];rfl

omit [Fintype I] in
theorem interior_line (v : Vec (Fin N × I)) (i : Fin N) {t : ℕ}
    (hi : i.val=t+1) (ht : t+2<N) :
    line (path N I v) i =
      (1/2:ℝ) • line v ⟨t,by omega⟩ + (1/2:ℝ) • line v ⟨t+2,ht⟩ := by
  let l : Fin N := ⟨t,by omega⟩
  let r : Fin N := ⟨t+2,ht⟩
  have he (j : Fin N) : edge i j = (if j=l then (1:ℝ)/2 else 0)+(if j=r then (1:ℝ)/2 else 0) := by
    unfold edge
    simp only [Fin.ext_iff,l,r]
    split_ifs <;> norm_num <;> omega
  ext x
  simp [line,path,he,add_mul,sum_add_distrib,ite_mul,l,r]

def history (L N : ℕ) (p : ℕ → Vec I) : Vec (Fin N × I) :=
  stack (samples N (packet L 0)) (fun i => p i)

omit [Fintype I] in
theorem history_line (L N : ℕ) (p : ℕ → Vec I) (i : Fin N) :
    line (history L N p) i = packet L 0 i • p i := rfl

omit [Fintype I] in
theorem history_zero (hL : 2 ≤ L) (p : ℕ → Vec I) (i : Fin (6*L+1))
    (hi : i.val ≤ 1 ∨ 6*L-1 ≤ i.val) : line (history L (6*L+1) p) i = 0 := by
  have hp : (0:ℝ)<L := by positivity
  have ht : time L 0 i < 1 ∨ 5 < time L 0 i := by
    rw [time,sub_zero,←div_eq_mul_inv,div_lt_iff₀ hp,lt_div_iff₀ hp]
    rcases hi with h|h
    · left;rw [one_mul];exact_mod_cast (show i.val<L by omega)
    right;exact_mod_cast (show 5*L < i.val by omega)
  rw [history_line,packet,wave_out _ ht,zero_smul]

omit [Fintype I] in
theorem boundary_zero (hL : 2 ≤ L) (p : ℕ → Vec I) (i : Fin (6*L+1))
    (hi : i.val=0 ∨ i.val=6*L) :
    line (path _ I (history L (6*L+1) p)) i = 0 := by
  ext x
  change ∑ j,edge i j * history L (6*L+1) p (j,x) = 0
  refine sum_eq_zero fun j _ => ?_
  unfold edge
  split
  · have hh := congrFun (history_zero hL p j (by omega)) x
    change history L (6*L+1) p (j,x) = 0 at hh
    rw [hh,mul_zero]
  rw [zero_mul]

end DirectProduct.Counting
