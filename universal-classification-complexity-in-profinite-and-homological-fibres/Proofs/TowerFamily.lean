module

public import Proofs.JointCovers
public import Proofs.Retracts

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter SemidirectProduct CategoryTheory ProfiniteFibres.Dilation Bounded
variable {A B D : Type} [CommGroup A] [Group B] [Group D]
def Towers (q : B →* D) (α : ℕ → B →* MulAut A) :=
  ∃ (U : ℕ → Subgroup A) (V : ℕ → Subgroup B) (h : ∀ i, Uniform (U i)),
    Farber U ∧ Farber V ∧ (∀ i, Farber (fun n => slice (α i) (h n) (V n))) ∧
    ∀ i j, Joint q (α i) (α j) h V

def Prescribed (E : ℕ → ℕ → Prop) :=
  ∃ (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A) (j : RankFour →* A), Localized j ∧
    ∀ (K : Type) [Group K] [Group.IsFinitelyPresented K] [Group.ResiduallyFinite K],
      NoTorsion K → ∀ δ : Torus →* MulAut K,
      ∃ (B : Type) (_ : Group B) (q : B →* Delta δ) (α : ℕ → B →* MulAut A),
        Groups E q α ∧ Towers q α

open Machine

theorem prescribed {E : ℕ → ℕ → Prop} (hw : WordModel E) : Prescribed E := by
  obtain ⟨Y,_,_,X,H,_,π,ρ,v,hr,hm,he,hf⟩ := Surface.simultaneous hw
  obtain ⟨A,_,_,j,h⟩ := exists_localized
  obtain ⟨d,hd⟩ := scales h
  obtain ⟨r,hr'⟩ := extend_aut h
  refine ⟨A,inferInstance,inferInstance,j,h,?_⟩
  intro K _ _ _ hk δ
  obtain ⟨k,V,hV,ht⟩ := base_tower δ Y
  obtain ⟨U,hU,hu⟩ := fibre_tower h
  have : Group.IsFinitelyPresented (P Y δ) := total_fp δ
  have := generated (P Y δ)
  let α (i) := model hd r δ ρ (v i)
  let q := retract (Big Y) δ
  have hg : Groups E q α := groups h hd hr' δ hk (big_mounted hm) (big_recipe hr) v
    (fun b => hf.2.1 (diagonal (remember Y) b)) he
  refine ⟨P Y δ,inferInstance,q,α,hg,U,V,hu,hU,hV,fun i => slice_farber (α i) hu hU hV,?_⟩
  intro i l
  obtain ⟨_,u,c,hc,hq,hV'⟩ := joint δ h hd (r:=r) ht hm (v i) (v l)
  exact matched_joint hu hU hV (hg.2.1 i).2.2.2.2.1 (hg.2.1 l).2.2.2.2.1 hc hq hV'

theorem tower_family : ∃ E, Universal E ∧ WordModel E ∧ Surface.Both E ∧ Prescribed E := by
  obtain ⟨E,h,hw,hb⟩ := Surface.universal_both
  exact ⟨E,h,hw,hb,prescribed hw⟩

end ProfiniteFibres.Tower
