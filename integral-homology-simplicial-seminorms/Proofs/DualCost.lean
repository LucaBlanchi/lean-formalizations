module

public import Proofs.RealTransfer
public import Proofs.Ordinary
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

namespace ZeroSeminorm.Cut

open Bar Digits
open scoped Classical
noncomputable section

variable {E K : Type} [Group E] [Group K] {n : ℕ} {j : E →* K}

/-- Hahn–Banach on the non-separated quotient by the boundary subspace. -/
theorem witness (x : C E n) : ∃ f : Z E n, ‖f‖ ≤ 1 ∧ cost x ≤ f.val x := by
  let V := LinearMap.range (bd E n).toLinearMap
  obtain ⟨g,hg,hx⟩ := exists_dual_vector'' ℝ (V.mkQL x)
  have he : g.comp V.mkQL ∈ Z E n := by
    intro w
    have hh : V.mkQL (bd E n w) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr ⟨w,rfl⟩
    rw [ContinuousLinearMap.comp_apply,hh,map_zero]
  refine ⟨⟨g.comp V.mkQL,he⟩,?_,?_⟩
  · change ‖g.comp V.mkQL‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    apply (g.le_opNorm _).trans
    exact mul_le_mul hg (Submodule.Quotient.norm_mk_le _ _) (norm_nonneg _) zero_le_one
  · change cost x ≤ g (V.mkQL x)
    rw [hx]
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := QuotientAddGroup.exists_norm_mk_lt
      (S:=V.toAddSubgroup) (V.mkQL x) (sub_pos.mpr h)
    change ‖z‖ < ‖V.mkQL x‖ + (cost x - ‖V.mkQL x‖) at hz'
    rw [add_sub_cancel] at hz'
    have hh : x-z ∈ V := (Submodule.Quotient.eq V).mp hz.symm
    obtain ⟨y,hy⟩ := hh
    change bd E n y = x-z at hy
    have hb := cost_le x y
    rw [hy,sub_sub_cancel] at hb
    exact not_lt_of_ge hb hz'

theorem pull_evaluation (u : Z K (n+1)) (v : Z E (n+1))
    (h : (pull j).lift n ((B K n).mkQ u) = (B E n).mkQ v)
    (x : C E (n+1)) (hx : bd E n x = 0) : u.val (induced j _ x) = v.val x := by
  rw [CochainMap.lift_apply] at h
  obtain ⟨w,hw⟩ := (memB _).mp ((Submodule.Quotient.eq _).mp h)
  have he : (pull j).act _ u.val = u.val.comp (induced j _) := by
    apply gen_ext
    intro t
    rw [pull_gen,ContinuousLinearMap.comp_apply,induced_gen]
  have hh := DFunLike.congr_fun hw x
  change w (bd E n x) = (pull j).act _ u.val x - v.val x at hh
  rw [hx,map_zero,he,ContinuousLinearMap.comp_apply] at hh
  exact sub_eq_zero.mp hh.symm

theorem dual_cost {T : Diagonal.C E (n+3) → Diagonal.C K (n+3)}
    {S : Diagonal.C E (n+2) → Diagonal.C K (n+2)}
    (h : Diagonal.SectionLaws j T S) (x : C E (n+2)) (hx : bd E (n+1) x = 0) :
    cost (induced j _ x) = cost x := by
  apply le_antisymm
  · apply le_cost
    intro y
    apply (cost_le _ (induced j _ y)).trans
    rw [← induced_bd,← map_sub]
    exact induced_contract _ _
  · obtain ⟨v,hv,he⟩ := witness x
    have hh := pull_evaluation (h.up v) v (h.left_inverse ((B E (n+1)).mkQ v)) x hx
    apply le_cost
    intro y
    let u := (h.up v).val
    have hn : ‖u‖ ≤ 1 := (h.up_bound v).trans hv
    have ht := u.le_opNorm (induced j _ x - bd K (n+2) y)
    rw [map_sub,show u (bd K (n+2) y) = 0 from (h.up v).property _,sub_zero,
      show u (induced j _ x) = v.val x from hh,Real.norm_eq_abs] at ht
    exact he.trans ((le_abs_self _).trans (ht.trans
      (mul_le_of_le_one_left (norm_nonneg _) hn)))

theorem real_isometry {J : Diagonal.I → Type} [∀ i, Group (J i)] (v : ∀ i, Diagonal.Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Diagonal.Amalgam.almost (v i).range)
    (hn : 1 ≤ n) (x : C E (n+2)) (hx : bd E (n+1) x = 0) :
    cost (induced ((Diagonal.star v).comp (Diagonal.embedding E)) _ x) = cost x := by
  obtain ⟨_,_,h⟩ := Diagonal.star_extension v hv hm hn
  exact dual_cost h x hx

end
end ZeroSeminorm.Cut
