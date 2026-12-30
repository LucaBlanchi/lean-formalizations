module

public import Proofs.Functional
public import Proofs.ChainsComparison
public import Proofs.Descend

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {G D : Type} [Group G] [Group D] {p : G →* D}
  {n : ℕ} {f : Raw G ℝ} {a : ℝ} {z : C G ℝ}

lemma test_mass (hz : Closed n z) (ha : 0 ≤ a) :
    (∀ y : C G ℝ, a ≤ mass (z + bd ℝ (n+1) y)) ↔
      ∃ f : Raw G ℝ, Cycle n f ∧ (∀ l, |f l| ≤ 1) ∧ eval ℝ f z = a := by
  constructor
  · intro hm
    obtain ⟨L,hL,hb,hl⟩ := functional ha hm
    refine ⟨_,dual_cycle L hb,?_,?_⟩
    · intro l
      rw [post_app,LinearMap.toAddMonoidHom_coe,simplex,crop]
      split
      · exact (hl _).trans (mass_single _).le
      simp
    rw [eval_proj,LinearMap.comp_apply,hz.1,hL]
  rintro ⟨f,hf,hb,rfl⟩ y
  have he := eval_estimate f hb (z + bd ℝ (n+1) y)
  rw [map_add,eval_bd hf,add_zero] at he
  exact (le_abs_self _).trans he

theorem seminorm (h : Bounded.IsometricComparison p) : Isometry p := by
  intro n z hz c
  by_cases hc : 0 ≤ c
  · rw [test_mass hz hc,test_mass (push_closed hz p) hc]
    constructor
    · rintro ⟨f,hf,hb,rfl⟩
      obtain ⟨b,hb,hb',he⟩ := descend h hf hb
      refine ⟨b,hb,hb',?_⟩
      have e := eval_exact he hz
      rwa [eval_sub,eval_pre,LinearMap.sub_apply,LinearMap.comp_apply,sub_eq_zero] at e
    rintro ⟨b,hb,hb',rfl⟩
    refine ⟨pre p b,hb.restr p,fun l => hb' _,?_⟩
    rw [eval_pre]; rfl
  exact iff_of_true (fun _ => (le_of_not_ge hc).trans (mass_nonneg _))
    (fun _ => (le_of_not_ge hc).trans (mass_nonneg _))

end Chains
end ProfiniteFibres.Ordinary
