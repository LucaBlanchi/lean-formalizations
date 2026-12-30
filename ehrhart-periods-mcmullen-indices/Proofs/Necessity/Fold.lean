module
public import Proofs.Necessity.Box

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

omit [Fintype ι] [LinearOrder J] [Fintype J] in
theorem grid_sum {T : Finset J} (hg : ∀ i ∈ T, Grid (w i • V i)) :
    Grid (∑ i ∈ T, w i • V i) := by
  induction T using Finset.induction_on with
  | empty => simp [Grid.zero]
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (hg i (mem_insert_self _ _)).add (ih fun _ hj => hg _ (mem_insert_of_mem hj))

omit [Fintype ι] in
theorem warp_grid (hw : Grid (bary V w)) (hv : Grid (bary V v))
    (hd : ∀ i ≠ m, Grid ((D:ℝ) • V i)) : Grid (bary V (warp m s D v w)) := by
  have hh : Grid (∑ i ∈ roll m s D v w,(D:ℝ) • V i) :=
    grid_sum (w:=fun _ => (D:ℝ)) fun i hi => hd i (mem_filter.mp hi).2.1
  simpa [bary,warp,add_smul,sub_smul,sum_add_distrib,sum_sub_distrib,ite_smul] using
    (show Grid (bary V v - bary V w + ∑ i ∈ roll m s D v w,(D:ℝ) • V i) from (hv.sub hw).add hh)

theorem warp_sum (hw : SumClass D h w) (hv : SumClass D h v) : SumClass D 0 (warp m s D v w) := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hv
  refine ⟨b-a+(roll m s D v w).card,?_⟩
  simp [warp,sum_add_distrib,sum_sub_distrib,ha,hb]
  ring

def tip (m : J) (s : Finset J) (h D : ℕ) (i : J) : ℝ :=
  if i = m then h else if i ∈ s then D else 0

def base (m : J) (s : Finset J) (h D : ℕ) (u w : J → ℝ) :=
  if w m = 0 then u else tip m s h D

def fold (m : J) (s : Finset J) (h D : ℕ) (u w : J → ℝ) :=
  warp m s D (base m s h D u w) w

omit [Fintype J] in
theorem fold_m {u : J → ℝ} (hu : u m = 0) :
    fold m s h D u w m = if w m = 0 then 0 else (h:ℝ)-w m := by
  rw [fold,warp_m]
  by_cases e : w m = 0 <;> simp [base,e,hu,tip]

omit [Fintype J] in
theorem fold_zero {u : J → ℝ} (hu : u m = 0) (hw : Box m s h D w) :
    fold m s h D u w m = 0 ↔ w m = 0 := by
  rw [fold_m hu]
  split <;> simp_all [sub_eq_zero,hw.1.2.ne']

omit [Fintype J] in
theorem fold_inj {u : J → ℝ} (hu : u m = 0) (hw : Box m s h D w) (hv : Box m s h D v)
    (e : fold m s h D u w = fold m s h D u v) : w = v := by
  have he : w m = 0 ↔ v m = 0 := by rw [← fold_zero hu hw,← fold_zero hu hv,e]
  unfold fold base at e
  simp only [he] at e
  exact warp_inj hw hv e

end EhrhartCaps.Nec
