module

public import Proofs.Appointments

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Bar
noncomputable section

variable {K J : Type} [Group K] [Group J]

abbrev pull (u : K →* J) :=
  restrictEH (bd K 2) (bd J 2) (induced u 2) (induced u 3) (induced_bd u)

def tests (a : Seq) (y : Exact (bd K 2)) (u : K →* J) :=
  ∀ k n : ℕ, ∃ (w : C K 3) (v : C J 3) (F : ℝ),
    bd J 2 v = induced u 2 (bd K 2 w) ∧ ‖bd K 2 w‖ ≤ 2 ∧
    ‖w‖ ≤ F+1 ∧ (n+1 : ℝ)*(‖v‖+1) ≤ F+1 ∧ y.val w = a k * F

theorem scalar {a q s t : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ∀ n : ℕ, ∃ m F : ℝ, 0 ≤ m ∧ (n+1 : ℝ)*(m+1) ≤ F+1 ∧
      |a*F| ≤ q*(F+1) + s*m + t) : |a| ≤ q := by
  by_contra! hq'
  obtain ⟨n,hn⟩ := exists_nat_gt ((q+s+t)/(|a|-q))
  have hh := (div_lt_iff₀ (sub_pos.mpr hq')).mp hn
  obtain ⟨m,F,hm,hF,he⟩ := h n
  have h₀ : (n:ℝ)*(m+1) ≤ F := by linarith
  have h₁ : 0 ≤ F := le_trans (by positivity) h₀
  rw [abs_mul,abs_of_nonneg h₁] at he
  have h₂ : (q+s+t)*(m+1) < (|a|-q)*F := by
    apply (mul_lt_mul_of_pos_right hh (show 0<m+1 by positivity)).trans_le
    rw [mul_comm (n:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq'.le)
  nlinarith [mul_nonneg hq hm,mul_nonneg ht hm]

theorem obstruction_norm {u : K →* J} {a : Seq} {y : Exact (bd K 2)}
    (h : tests a y u) (x : Exact (bd J 2)) (b : Co K 2) (r : Exact (bd K 2))
    (hr : ∀ w, y.val w = r.val w + x.val (induced u 3 w) + b (bd K 2 w)) :
    ‖a‖ ≤ ‖r‖ := by
  refine (BoundedContinuousFunction.norm_le (f:=a) (norm_nonneg r.val)).mpr ?_
  intro k
  rw [Real.norm_eq_abs]
  apply scalar (norm_nonneg r.val) (norm_nonneg x.val) (show 0 ≤ ‖b‖*2 by positivity)
  intro n
  obtain ⟨w,v,F,hv,hz,hw,hF,he⟩ := h k n
  refine ⟨‖v‖,F,norm_nonneg _,hF,?_⟩
  obtain ⟨B,hB⟩ := x.property
  have hX : x.val (induced u 3 w) = x.val v := by
    rw [← hB,← induced_bd,← hB v,hv]
  rw [← he,hr,hX,← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((r.val.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
      (x.val.le_opNorm _)))
    ((b.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))))

theorem separation {u : K →* J} {a : Seq} {y : Exact (bd K 2)}
    (h : tests a y u) (X : EH (bd J 2)) :
    ‖a‖ ≤ ‖(Boundaries (bd K 2)).mkQ y - pull u X‖ := by
  obtain ⟨x,rfl⟩ := (Boundaries (bd J 2)).mkQ_surjective X
  let z := y - restrictExact (bd K 2) (bd J 2) (induced u 2) (induced u 3) (induced_bd u) x
  let V := Boundaries (bd K 2)
  change ‖a‖ ≤ ‖V.mkQ y - V.mkQ _‖
  rw [← map_sub]
  change ‖a‖ ≤ ‖V.mkQ z‖
  by_contra! hs
  obtain ⟨r,hr,hr'⟩ := QuotientAddGroup.exists_norm_mk_lt (S:=V.toAddSubgroup)
    (V.mkQ z) (sub_pos.mpr hs)
  change ‖r‖ < ‖V.mkQ z‖ + (‖a‖ - ‖V.mkQ z‖) at hr'
  rw [add_sub_cancel] at hr'
  obtain ⟨b,hb⟩ := (show z - r ∈ V from (Submodule.Quotient.eq V).mp hr.symm)
  apply not_lt_of_ge (obstruction_norm h x b r ?_) hr'
  intro w
  rw [hb]
  change y.val w = _ + _ + (y.val w - x.val (induced u 3 w) - r.val w)
  ring

end
end ZeroSeminorm.Obstruction
