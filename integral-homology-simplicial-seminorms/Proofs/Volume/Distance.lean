module
public import Proofs.Volume.Experiment
public import Proofs.Volume.Ceiling
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Bar Obstruction
variable {L : ℕ} {J : Type} [Group J] [Group.IsFinitelyPresented J]
  {s : Seq} {y : Exact (bd (K L) 2)}

theorem obstruct (u : K L →* J)
    (h : ∀ k, trialAt L k s y) (x : Exact (bd J 2)) (b : Co (K L) 2) (r : Exact (bd (K L) 2))
    (hr : ∀ w, y.val w = r.val w + x.val (induced u 3 w) + b (bd (K L) 2 w)) :
    ‖s‖ ≤ ‖r‖ := by
  obtain ⟨B,hB⟩ := x.property
  obtain ⟨g,pg,hg⟩ := ceiling u x B hB
  refine (BoundedContinuousFunction.norm_le (f:=s) (norm_nonneg r.val)).mpr ?_
  intro k
  rw [Real.norm_eq_abs]
  apply scalar (norm_nonneg r.val) (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ ‖b‖*2 by positivity)
  intro n
  obtain ⟨i,d,hi,hd,e⟩ := target_index pg k n
  obtain ⟨w,z,hw,hz,hf,hy⟩ := h k i hi (by obtain ⟨h,_⟩ := hd; exact h)
  rw [output_eq hd,e] at hf
  push_cast at hf
  refine ⟨g i,z,by positivity,hf,?_⟩
  have hx : ‖x.val (induced u 3 w)‖ ≤ (g i:ℝ) := by
    rw [← hB,← induced_bd,hw,map_mark,Real.norm_eq_abs]
    exact hg i
  rw [← hy,hr,← Real.norm_eq_abs,one_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((r.val.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) hx))
    ((b.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by rw [hw];exact norm_mark _ _) (norm_nonneg _))))

theorem apart (u : K L →* J) (h : ∀ k, trialAt L k s y) (X : EH (bd J 2)) :
    ‖s‖ ≤ ‖(Boundaries (bd (K L) 2)).mkQ y - Obstruction.pull u X‖ := by
  obtain ⟨x,rfl⟩ := (Boundaries (bd J 2)).mkQ_surjective X
  let z := y - restrictExact (bd (K L) 2) (bd J 2) (induced u 2) (induced u 3) (induced_bd u) x
  let V := Boundaries (bd (K L) 2)
  change ‖s‖ ≤ ‖V.mkQ y - V.mkQ _‖
  rw [← map_sub]
  change ‖s‖ ≤ ‖V.mkQ z‖
  by_contra! hs
  obtain ⟨r,hr,hr'⟩ := QuotientAddGroup.exists_norm_mk_lt (S:=V.toAddSubgroup)
    (V.mkQ z) (sub_pos.mpr hs)
  change ‖r‖ < ‖V.mkQ z‖ + (‖s‖ - ‖V.mkQ z‖) at hr'
  rw [add_sub_cancel] at hr'
  obtain ⟨b,hb⟩ := (show z - r ∈ V from (Submodule.Quotient.eq V).mp hr.symm)
  apply not_lt_of_ge (obstruct u h x b r ?_) hr'
  intro w
  rw [hb]
  change y.val w = _ + _ + (y.val w - x.val (induced u 3 w) - r.val w)
  ring

end ZeroSeminorm.Vol
