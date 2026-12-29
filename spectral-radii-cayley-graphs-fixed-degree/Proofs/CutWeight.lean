module
public import Proofs.ShiftFinite
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

def cell (S : I → G) (f : G → ℝ) (j i : Pos n) (z : G × I) :=
  if i ≤ j then f z.1 else f (z.1 * S z.2)
def part (S : I → G) (f : G → ℝ) (x : State n I G) (j : Pos n) :=
  ∏ i, cell S f j i (x i)
def rest (S : I → G) (f : G → ℝ) (x : State n I G) (j : Pos n) :=
  ∏ i : Fin n, cell S f j i.succ (x i.succ)
def dual (S : I → G) (f : G → ℝ) (x : State n I G) (j : Pos n) :=
  f ((x 0).1 * S (x 0).2) * rest S f x j

variable (f : G → ℝ) (x : State n I G)

omit [AddCommGroup I] in
theorem split_part (j : Pos n) : part S f x j = f (x 0).1 * rest S f x j := by
  rw [part,Fin.prod_univ_succ]
  congr 1

theorem rest_change (j : Pos n) (a : I) : rest S f (change a x) j = rest S f x j := by
  simp [rest,change]

theorem part_change (j : Pos n) (a : I) : part S f (change a x) j = part S f x j := by
  rw [split_part,split_part,rest_change];rfl

theorem dual_change [Fintype I] (j : Pos n) :
    (∑ a : I, dual S f (change a x) j) = adj S f (x 0).1 * rest S f x j := by
  unfold dual
  simp only [rest_change,← Finset.sum_mul]
  congr 1
  simp only [change,ite_true]
  exact Equiv.sum_comp (Equiv.addLeft (x 0).2) (fun i => f ((x 0).1 * S i))

omit [AddCommGroup I] in
theorem dual_prod (j : Pos n) : dual S f x j =
    ∏ i : Pos n, if i = 0 then f ((x i).1 * S (x i).2) else cell S f j i (x i) := by
  rw [Fin.prod_univ_succ]
  simp [dual,rest]

omit [AddCommGroup I] in
theorem next_part (hs : ∀ i, S i * S i = 1) (j : Fin n) : part S f (next S x) j.castSucc = part S f x j.succ := by
  unfold part
  rw [← Equiv.prod_comp (finRotate (n+1)) (fun i => cell S f j.succ i (x i))]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = Fin.last n
  · subst i
    have hn : ¬ Fin.last n ≤ j.castSucc := by simp [Fin.le_def]
    simp only [next,ite_true,finRotate_last,cell,ite_eq_right hn,turn,ite_eq_left (Fin.zero_le _),mul_assoc,hs,mul_one]
  rw [next,ite_eq_right h]
  have e : finRotate (n+1) i ≤ j.succ ↔ i ≤ j.castSucc := by
    rw [Fin.le_def,coe_finRotate_of_ne_last h,Fin.val_succ,Fin.le_def,Fin.val_castSucc]
    omega
  simp only [cell,e]

omit [AddCommGroup I] in
theorem next_last : part S f (next S x) (Fin.last n) = dual S f x (Fin.last n) := by
  rw [part,dual_prod,← Equiv.prod_comp (finRotate (n+1))
    (fun i => if i = 0 then f ((x i).1 * S (x i).2) else cell S f (Fin.last n) i (x i))]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = Fin.last n
  · subst i
    simp only [next,ite_true,finRotate_last,cell,ite_eq_left le_rfl,turn]
  have e : finRotate (n+1) i ≠ 0 := fun he => h ((finRotate _).injective (he.trans finRotate_last.symm))
  simp only [cell,next,ite_eq_right e,ite_eq_right h,ite_eq_left (Fin.le_last _)]

omit [AddCommGroup I] in
theorem prev_part (hs : ∀ i, S i * S i = 1) (j : Fin n) :
    part S f (prev S x) j.succ = part S f x j.castSucc := by
  have hh : next S (prev S x) = x := push_push hs false x
  rw [← next_part f _ hs,hh]

omit [AddCommGroup I] in
theorem prev_first (hn : 0 < n) :
    part S f (prev S x) 0 = dual S f x 0 := by
  rw [part,dual_prod,← Equiv.prod_comp (finRotate (n+1))
    (fun i => cell S f 0 i (prev S x i))]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = Fin.last n
  · subst i
    have hh : ¬Fin.last n ≤ (0 : Pos n) := by simp [hn.ne']
    simp only [prev,finRotate_last,ite_true,cell,le_refl,turn,ite_eq_right (last_ne hn),ite_eq_right hh]
  have e : finRotate (n+1) i ≠ 0 := fun he => h ((finRotate _).injective (he.trans finRotate_last.symm))
  have ee : ¬ finRotate (n+1) i ≤ 0 := fun he => e (le_antisymm he (Fin.zero_le _))
  simp only [cell,prev,ite_eq_right e,ite_eq_right ee,Equiv.symm_apply_apply]
  by_cases hi : i = 0
  · simp [hi]
  · rw [ite_eq_right hi,ite_eq_right (show ¬i ≤ 0 from fun he => hi (le_antisymm he (Fin.zero_le _)))]

end Rotor
end
end SpectralRadii.Walk
