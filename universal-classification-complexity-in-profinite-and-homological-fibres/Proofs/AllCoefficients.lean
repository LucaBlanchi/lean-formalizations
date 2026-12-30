module

public import Proofs.CoefficientLift
public import Mathlib.Algebra.Category.Grp.EnoughInjectives

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M N Q : Type} [Group G] [Group D] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  {p : G →* D} {n : ℕ} {f : Raw G M}

lemma chase (i : M →+ N) (q : N →+ Q)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : ∀ y, q y = 0 ↔ ∃ x, i x = y)
    (hN : ConeIso p N) (hQ : ConeIso p Q) : ConeIso p M := by
  intro n f g hf hg e
  have hh := hN n _ _ (hf.map i) ((hg.regular.map i).cyc (by
    rw [← post_d,hg.eq,map_zero])) (by rw [← post_d,e,post_res])
  obtain ⟨x,y,hx,hy,hy',hx'⟩ := hh
  cases n with
  | zero =>
    have hz : g = 0 := post_inj i hi (by rw [← hy',hy.vanish,map_zero,map_zero])
    exact ⟨0,0,Regular.zero,Regular.zero,by rw [hz,map_zero],
      by rw [hf.vanish,map_zero,map_zero,sub_zero]⟩
  | succ n =>
    obtain ⟨a,b,ha,hb,ea,eb,hb',ha'⟩ := clean_pair q hq hQ x y (n:=n) hx hy
      (by rw [← post_d,hy',composite_zero i q he])
      (by rw [← post_d,hx',map_sub,post_res,composite_zero i q he,zero_sub])
    obtain ⟨u,hu,eu⟩ := lift_exact i q he ha ea
    obtain ⟨v,hv,ev⟩ := lift_exact i q he hb eb
    refine ⟨u,v,hu,hv,post_inj i hi ?_,post_inj i hi ?_⟩
    · rw [post_d,ev,hb',hy']
    rw [post_d,eu,map_sub,post_res,ev]
    rw [hx',sub_add_cancel] at ha'
    exact eq_sub_of_add_eq ha'

theorem all_coefficients
    (h : ∀ (I : Type) [AddCommGroup I] [Module.Injective ℤ I], OrdinaryComparison p I)
    (M : Type) [AddCommGroup M] : OrdinaryComparison p M := by
  let N := CharacterModule M → AddCircle (1:ℚ)
  let i : M →+ N := {
    toFun := fun x c => c x
    map_zero' := by funext c; exact map_zero c
    map_add' := by intro x y; funext c; exact map_add c _ _ }
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx; exact CharacterModule.eq_zero_of_character_apply (fun c => congrFun hx c)
  let Q := N ⧸ i.range
  let q := QuotientAddGroup.mk' i.range
  have : Module.Injective ℤ N := (Module.Baer.of_divisible N).injective
  let : DivisibleBy Q ℤ := Function.Surjective.divisibleBy q QuotientAddGroup.mk_surjective (fun a n => map_zsmul q n a)
  have : Module.Injective ℤ Q := (Module.Baer.of_divisible Q).injective
  exact cone_ordinary (chase i q hi QuotientAddGroup.mk_surjective
    (fun y => QuotientAddGroup.eq_zero_iff _) (ordinary_cone (h N)) (ordinary_cone (h Q)))

end ProfiniteFibres.Ordinary
