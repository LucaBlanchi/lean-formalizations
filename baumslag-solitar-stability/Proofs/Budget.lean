module
public import Proofs.Affine
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
variable {X : Type} [Fintype X]


def budget (Q n : ℕ) := n*Q^(n/2)

variable {q i j : ℤ} {Q L : ℕ} {u v : Word}

theorem bud_mono (h : 2 ≤ Q) : Monotone (budget Q) := by
  intro m n e
  exact Nat.mul_le_mul e (Nat.pow_le_pow_right (by omega) (by omega))

theorem bud_add (h : 2 ≤ Q) (m n : ℕ) : budget Q m + budget Q n ≤ budget Q (m+n) := by
  unfold budget
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (by omega)))

theorem inside (h : 2 ≤ q.natAbs) (r : Walk q u i) :
    i.natAbs ≤ budget q.natAbs u.length := by
  induction r with
  | empty => simp [budget]
  | pos => simp [budget]
  | neg => simp [budget]
  | join _ _ a b =>
    rw [List.length_append]
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add a b).trans (bud_add h _ _))
  | @wrap u i r a =>
    simp only [Int.natAbs_mul,List.length_cons,List.length_append,List.length_nil]
    apply (Nat.mul_le_mul_left q.natAbs a).trans
    unfold budget
    rw [show (u.length+1+1)/2=u.length/2+1 by omega,pow_succ',mul_left_comm]
    exact Nat.mul_le_mul_right _ (by omega)

def Fits (q : ℤ) (L : ℕ) (u : Word) (i : ℤ) :=
  u.length ≤ L ∧ i.natAbs ≤ budget q.natAbs (L-u.length)

theorem fits_left (h : 2 ≤ q.natAbs) (a : Fits q L (u++v) (i+j)) (r : Walk q v j) :
    Fits q L u i := by
  unfold Fits at *
  rw [List.length_append] at a
  refine ⟨by omega,?_⟩
  have t := Int.natAbs_sub_le (i+j) j
  rw [add_sub_cancel_right] at t
  exact t.trans ((Nat.add_le_add a.2 (inside h r)).trans
    ((bud_add h _ _).trans (bud_mono h (by omega))))

theorem fits_inside (h : 2 ≤ q.natAbs) (a : Fits q L (Letter.up::(u++[Letter.down])) (q*i)) :
    Fits q L u i := by
  simp only [Fits,List.length_cons,List.length_append,List.length_nil,Int.natAbs_mul] at a
  exact ⟨by omega,(Nat.le_mul_of_pos_left i.natAbs (by omega : 0 < q.natAbs)).trans
    (a.2.trans (bud_mono h (by omega)))⟩

theorem small (h : 2 ≤ q.natAbs) (r : Walk q u i) (a : Fits q L u i) :
    i.natAbs ≤ L*q.natAbs^(L/4) := by
  by_cases k : u.length ≤ L/2
  · exact (inside h r).trans (Nat.mul_le_mul a.1 (Nat.pow_le_pow_right (by omega) (by omega)))
  exact a.2.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem fcost (A T : Perm X) (q i : ℤ) :
    dist (T*A^i*T⁻¹) (A^(q*i)) ≤ i.natAbs * dist (T*A) (A^q*T) := by
  rw [← MulAut.conj_apply,map_zpow,zpow_mul]
  refine (zpower _ _ _).trans_eq ?_
  rw [MulAut.conj_apply,← right (T*A*T⁻¹) (A^q) T,inv_mul_cancel_right]

theorem walk_cost (A T : Perm X) (h : 2 ≤ q.natAbs) (r : Walk q u i)
    (a : Fits q L u i) :
    dist (read A T u) (A^i) ≤ u.length * ((L*q.natAbs^(L/4) : ℕ) * dist (T*A) (A^q*T)) := by
  have hn := nonneg (T*A) (A^q*T)
  induction r with
  | empty => simp [read]
  | pos => simpa [read,val] using
      (show 0 ≤ ((L*q.natAbs^(L/4) : ℕ) : ℝ) * dist (T*A) (A^q*T) by positivity)
  | neg => simpa [read,val] using
      (show 0 ≤ ((L*q.natAbs^(L/4) : ℕ) : ℝ) * dist (T*A) (A^q*T) by positivity)
  | @join u v i j p r ih ik =>
    have a' : Fits q L (v++u) (j+i) := by
      simpa only [Fits,List.length_append,add_comm v.length,add_comm j] using a
    rw [app,zpow_add,List.length_append,Nat.cast_add,add_mul]
    exact (mul _ _ _ _).trans (add_le_add (ih (fits_left h a r)) (ik (fits_left h a' p)))
  | @wrap u i r ih =>
    have p := fits_inside h a
    have e : read A T (Letter.up::(u++[Letter.down])) = T*read A T u*T⁻¹ := by
      simp [read,val,mul_assoc]
    rw [e]
    refine (tri _ (T*A^i*T⁻¹) _).trans ?_
    rw [right,left]
    have b := (fcost A T q i).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (small h r p)) hn)
    refine (add_le_add (ih p) b).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

theorem null_cost (A T : Perm X) (h : 2 ≤ q.natAbs) (r : Null q u) :
    dist (read A T u) 1 ≤ u.length * ((u.length:ℝ)*q.natAbs^(u.length/4)*dist (T*A) (A^q*T)) := by
  obtain ⟨a,b,rfl,g⟩ := parse_null h r
  rw [rotate_dist]
  have z := walk_cost A T h g (L := (b++a).length) ⟨le_rfl,by simp⟩
  simpa only [zpow_zero,Nat.cast_mul,Nat.cast_pow,List.length_append,add_comm a.length] using z

end BSStability
