module

public import Proofs.Evaluate

@[expose] public section

namespace ZeroSeminorm.Diagonal.SectionLaws

open scoped Classical
noncomputable section

variable {E K : Type} [Group E] [Group K] {n : ℕ} {j : E →* K}
    {T : C E (n+3) → C K (n+3)} {S : C E (n+2) → C K (n+2)} (h : SectionLaws j T S)

def up (x : Bar.Z E (n+2)) : Bar.Z K (n+2) :=
  ⟨pack (h.contract _ (closed_antisym x) _ (bound_antisym _)),by
    apply closed_of_eval
    rw [eval_pack _ (h.maps _ (closed_antisym x)).2.1]
    exact (h.maps _ (closed_antisym x)).2.2⟩

theorem up_eval (x : Bar.Z E (n+2)) :
    eval (h.up x).val = T (antisym x.val) :=
  eval_pack (h.contract _ (closed_antisym x) _ (bound_antisym _)) (h.maps _ (closed_antisym x)).2.1

theorem up_bound (x : Bar.Z E (n+2)) : ‖h.up x‖ ≤ ‖x‖ := by
  change ‖(h.up x).val‖ ≤ ‖x.val‖
  apply Bar.norm_of_gens (h.up x).val (norm_nonneg x.val)
  intro t
  change |eval (h.up x).val t| ≤ _
  rw [h.up_eval]
  exact (h.contract _ (closed_antisym x) _ (bound_antisym _)).2 t

theorem up_lin (x y : Bar.Z E (n+2)) (r : ℝ) :
    h.up (r • x + y) = r • h.up x + h.up y := by
  apply Subtype.ext
  apply Bar.gen_ext
  intro t
  change eval (h.up (r • x + y)).val t =
    r * eval (h.up x).val t + eval (h.up y).val t
  rw [h.up_eval,h.up_eval,h.up_eval,antisym_linear,
    h.linear _ _ (closed_antisym x) (closed_antisym y)]
  rfl

theorem up_add (x y : Bar.Z E (n+2)) : h.up (x + y) = h.up x + h.up y := by
  simpa using h.up_lin x y 1

theorem up_smul (x : Bar.Z E (n+2)) (r : ℝ) : h.up (r • x) = r • h.up x := by
  have he := h.up_lin x x r
  rw [h.up_add] at he
  exact add_right_cancel he

def linearUp : Bar.Z E (n+2) →L[ℝ] Bar.Z K (n+2) :=
  let L : Bar.Z E (n+2) →ₗ[ℝ] Bar.Z K (n+2) :=
    { toFun := h.up, map_add' := h.up_add, map_smul' := fun r x => h.up_smul x r }
  ⟨L,by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    refine ⟨ε,hε,fun y hy => ?_⟩
    have H := h.up_bound (y-x)
    change ‖L (y-x)‖ ≤ _ at H
    have Hsub : L (y-x) = L y - L x := by
      have hh : y-x+x = y := Subtype.ext (sub_add_cancel y.val x.val)
      have he := L.map_add (y-x) x
      rw [hh] at he
      apply Subtype.ext
      change (L (y-x)).val = (L y).val - (L x).val
      exact eq_sub_iff_add_eq.mpr (congrArg Subtype.val he.symm)
    rw [Hsub] at H
    change dist (L y).val (L x).val < ε
    change dist y.val x.val < ε at hy
    rw [dist_eq_norm];rw [dist_eq_norm] at hy
    exact H.trans_lt hy⟩

theorem up_boundary {x : Bar.Z E (n+2)} (hx : x ∈ Bar.B E (n+1)) :
    h.up x ∈ Bar.B K (n+1) := by
  obtain ⟨f,hf⟩ := (Bar.memB _).mp hx
  have he : d (antisym f) = antisym x.val := by rw [← antisym_comp,hf]
  obtain ⟨_,hi,hd⟩ := h.lift _ (alt_antisym f) (inv_antisym f)
  obtain ⟨_,hb⟩ := h.bounded _ (alt_antisym f) (inv_antisym f) _ _
    (bound_antisym f) (show supBound _ ‖x.val‖ by rw [he];exact bound_antisym _)
  apply (Bar.memB _).mpr
  refine ⟨pack hb,Bar.gen_ext fun t => ?_⟩
  change eval ((pack hb).comp (Bar.bd K (n+1))) t = eval (h.up x).val t
  rw [eval_comp,eval_pack hb hi,h.up_eval,hd,he]

def sectionMap : Bar.HBound E (n+1) →L[ℝ] Bar.HBound K (n+1) :=
  (Bar.B E (n+1)).liftQL ((Bar.B K (n+1)).mkQL.comp h.linearUp) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h.up_boundary hx))

theorem section_mk (x : Bar.Z E (n+2)) : h.sectionMap ((Bar.B E (n+1)).mkQ x) =
    (Bar.B K (n+1)).mkQ (h.up x) := rfl

theorem left_inverse : Function.LeftInverse ((Bar.pull j).lift (n+1)) h.sectionMap := by
  intro u
  obtain ⟨x,rfl⟩ := (Bar.B E (n+1)).mkQ_surjective u
  rw [h.section_mk,Bar.CochainMap.lift_apply]
  apply (Submodule.Quotient.eq _).mpr
  apply (Bar.memB _).mpr
  let A := signedAction E
  refine ⟨-(x.val.comp (A.prism (n+1))),?_⟩
  apply Bar.gen_ext
  intro t
  change -x.val (A.prism (n+1) (Bar.bd E (n+1) (Bar.gen t))) =
    (Bar.pull j).act _ (h.up x).val (Bar.gen t) - x.val (Bar.gen t)
  rw [Bar.pull_gen]
  change _ = eval (h.up x).val (j ∘ t) - _
  rw [h.up_eval,h.restrict _ (closed_antisym x)]
  have he : x.val (Bar.bd E (n+2) (A.prism (n+2) (Bar.gen t))) = 0 := x.property _
  rw [A.identity,map_sub,map_sub] at he
  change _ = x.val (A.alt (n+2) (Bar.gen t)) - _
  linarith

theorem isometry (x : Bar.HBound E (n+1)) : ‖h.sectionMap x‖ = ‖x‖ := by
  apply le_antisymm
  · by_contra! h'
    obtain ⟨z,hz,hz'⟩ := QuotientAddGroup.exists_norm_mk_lt
      (S := (Bar.B E (n+1)).toAddSubgroup) x (sub_pos.mpr h')
    change ‖z‖ < ‖x‖ + (‖h.sectionMap x‖ - ‖x‖) at hz'
    rw [add_sub_cancel] at hz'
    change (Bar.B E (n+1)).mkQ z = x at hz
    rw [← hz,h.section_mk] at hz'
    exact (not_lt.mpr ((Submodule.Quotient.norm_mk_le _ (h.up z)).trans (h.up_bound z))) hz'
  · have hh := (Bar.pull j).contraction (h.sectionMap x)
    rwa [h.left_inverse x] at hh

end
end ZeroSeminorm.Diagonal.SectionLaws
