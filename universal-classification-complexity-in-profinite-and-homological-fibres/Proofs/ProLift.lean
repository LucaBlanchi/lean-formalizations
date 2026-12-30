module

public import Proofs.ProCone
public import Proofs.AllCoefficients

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M N Q : Type} [Group G] [Group D] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  {p : G →* D} {n : ℕ} {f : Raw G M}
variable {E : Type} [Group E] {q : G →* E} {u : E →* D}
variable (φ : N →+ Q) (hq : Function.Surjective φ)
include hq in
lemma clean_later (hu : Refines p q u) (hc : ConeStep p q u Q)
    (x : Raw G N) (y : Raw D N) (hx : Regular n x) (hy : Regular (n+1) y)
    (hy' : d (post φ y) = 0) (hx' : d (post φ x) = - res p (post φ y)) :
    ∃ a b, Regular n a ∧ Regular (n+1) b ∧ post φ a = 0 ∧ post φ b = 0 ∧
      d b = res u (d y) ∧ d a + res q b = d x + res p y := by
  obtain ⟨c,t,hc,ht,ht',hc'⟩ := hc n _ _ (hx.map φ).neg ((hy.map φ).cyc hy')
    (by rw [map_neg,hx',neg_neg])
  obtain ⟨C,hC,eC⟩ := hc.lift φ (fun _ => hq _)
  obtain ⟨T,hT,eT⟩ := ht.lift φ (fun _ => hq _)
  refine ⟨x + res q T + d C,res u y - d T,(hx.add (hT.restr q)).add hC.der',
    (hy.restr u).sub hT.der,?_,?_,?_,?_⟩
  · rw [map_add,map_add,post_res,post_d,eT,eC,hc']; abel
  · rw [map_sub,post_res,post_d,eT,ht',sub_self]
  · rw [map_sub,dd,sub_zero,res_d]
  rw [map_add,map_add,map_sub,dd,res_d,lower_pull hu]; abel

lemma later_chase (i : M →+ N) (φ : N →+ Q)
    (hi : Function.Injective i) (hq : Function.Surjective φ)
    (he : ∀ y, φ y = 0 ↔ ∃ x, i x = y)
    {R : Type} [Group R] {r : G →* R} {v : R →* E} (hv : Refines q r v)
    (hN : ConeStep p q u N) (hQ : ConeStep q r v Q) : ConeStep p r (u.comp v) M := by
  intro n f g hf hg e
  have hh := hN n _ _ (hf.map i) ((hg.regular.map i).cyc (by
    rw [← post_d,hg.eq,map_zero])) (by rw [← post_d,e,post_res])
  obtain ⟨x,y,hx,hy,hy',hx'⟩ := hh
  cases n with
  | zero =>
    have hz : res u g = 0 := post_inj i hi (by rw [post_res,← hy',hy.vanish,map_zero,map_zero])
    exact ⟨0,0,Regular.zero,Regular.zero,by rw [show res (u.comp v) g = res v (res u g) from (res_res v u g).symm,hz,map_zero,map_zero],
      by rw [hf.vanish,map_zero,map_zero,sub_zero]⟩
  | succ n =>
    obtain ⟨a,b,ha,hb,ea,eb,hb',ha'⟩ := clean_later φ hq hv hQ x y (n:=n) hx hy
      (by rw [← post_d,hy',← post_res,composite_zero i φ he])
      (by rw [← post_d,hx',map_sub,post_res,composite_zero i φ he,zero_sub])
    obtain ⟨u,hu,eu⟩ := lift_exact i φ he ha ea
    obtain ⟨v,hv,ev⟩ := lift_exact i φ he hb eb
    refine ⟨u,v,hu,hv,post_inj i hi ?_,post_inj i hi ?_⟩
    · rw [post_d,ev,hb',hy',post_res,res_res]; rfl
    rw [post_d,eu,map_sub,post_res,ev]
    rw [hx',sub_add_cancel] at ha'
    exact eq_sub_of_add_eq ha'

theorem later_coefficients {R : Type} [Group R] {r : G →* R} {v : R →* E}
    (h : ∀ (I : Type) [AddCommGroup I] [Module.Injective ℤ I], Ladder I 5 p q u)
    (k : ∀ (I : Type) [AddCommGroup I] [Module.Injective ℤ I], Ladder I 5 q r v)
    (M : Type) [AddCommGroup M] : ConeStep p r (u.comp v) M := by
  let N := CharacterModule M → AddCircle (1:ℚ)
  let i : M →+ N := {
    toFun := fun x c => c x
    map_zero' := by funext c; exact map_zero c
    map_add' := by intro x y; funext c; exact map_add c _ _ }
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx; exact CharacterModule.eq_zero_of_character_apply (fun c => congrFun hx c)
  let Q := N ⧸ i.range
  let φ := QuotientAddGroup.mk' i.range
  have : Module.Injective ℤ N := (Module.Baer.of_divisible N).injective
  let : DivisibleBy Q ℤ := Function.Surjective.divisibleBy φ QuotientAddGroup.mk_surjective (fun a n => map_zsmul φ n a)
  have : Module.Injective ℤ Q := (Module.Baer.of_divisible Q).injective
  exact later_chase i φ hi QuotientAddGroup.mk_surjective
    (fun y => QuotientAddGroup.eq_zero_iff _) (k Q).refines (h N).cone (k Q).cone


end ProfiniteFibres.Ordinary
