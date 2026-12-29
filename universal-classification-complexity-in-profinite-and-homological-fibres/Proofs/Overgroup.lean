module

public import Proofs.Invisible

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid

def Kills {G H : Type} [Group G] [Group H] (i : G →* H) (S : Set G) :=
  ∀ (F : Type) [Group F] [Finite F] (f : H →* F),
    (∀ s ∈ S, f (i s) = 1) ∧ (f.comp i = 1 → f = 1)

def Infty {G : Type} [Group G] (x : G) := Function.Injective (zpowersHom G x)

lemma Infty.image {G H : Type} [Group G] [Group H] (i : G →* H) (hi : Function.Injective i)
    {x : G} (hx : Infty x) : Infty (i x) := by
  intro u v he
  apply hx; apply hi
  simpa using he

def Enlarged {G : Type} [Group G] (S : Set G) :=
  ∃ (H : Type) (_ : Group H) (_ : Group.IsFinitelyPresented H) (i : G →* H),
    Function.Injective i ∧ Kills i S

lemma add_marker {G : Type} [Group G] {S : Set G} (h : Enlarged S)
    (x : G) (hx : Infty x) : Enlarged (insert x S) := by
  obtain ⟨H,_,_,i,hi,hh⟩ := h
  let a := zpowersHom H (i x)
  let b := zpowersHom Higman.H Higman.x
  let u := Glue.left a b
  let v := Glue.right a b
  have hu : Function.Injective u :=
    PushoutI.of_injective (diagram_inj (hx.image i hi) Higman.x_inf) false
  refine ⟨Glue a b,inferInstance,inferInstance,u.comp i,hu.comp hi,?_⟩
  intro F _ _ f
  have hv : f.comp v = 1 := MonoidHom.ext (Higman.invisible _ (f.comp v))
  obtain ⟨hs,hi'⟩ := hh _ (f.comp u)
  constructor
  · intro s h
    rcases h with (rfl | h)
    · have he := Glue.identify a b (Multiplicative.ofAdd 1)
      have h' : u (i s) = v Higman.x := by simpa [u,v,a,b] using he
      rw [MonoidHom.comp_apply,h']
      exact DFunLike.congr_fun hv _
    · exact hs s h
  · intro hh'
    apply Glue.ext
    · exact hi' hh'
    · exact hv

lemma kill_set {G : Type} [Group G] [Group.IsFinitelyPresented G] {S : Set G} (hs : S.Finite)
    (h : ∀ s ∈ S, Infty s) : Enlarged S := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨G,_,inferInstance,MonoidHom.id _,Function.injective_id,
      fun _ _ _ _ => ⟨by simp,fun e => e⟩⟩
  | @insert x s _ _ ih =>
    exact add_marker (ih (fun g hg => h _ (.inr hg))) x (h x (.inl rfl))

abbrev oneZ : Z := Multiplicative.ofAdd 1

lemma marker_inf {G : Type} [Group G] (g : G) : Infty (g,oneZ) := by
  intro u v he
  apply Multiplicative.toAdd.injective
  simpa [oneZ] using congrArg (fun p : G × Z => p.2.toAdd) he

theorem overgroup (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : Infinite K)
      (i : G →* K) (z : K), Function.Injective i ∧ z⁻¹ ≠ z ∧ Invisible K := by
  obtain ⟨S,hS,hs⟩ := Group.fg_iff.mp (generated G)
  have := fp_prod (G:=G) (H:=Z)
  obtain ⟨K,_,_,i,hi,hh⟩ := kill_set
    ((hs.insert 1).image (fun x => (x,oneZ))) (by rintro _ ⟨g,_,rfl⟩; exact marker_inf g)
  have hu : (i (1,oneZ))⁻¹ ≠ i (1,oneZ) := by
    rw [← map_inv,hi.ne_iff]
    intro he
    have e := congrArg (fun p : G × Z => p.2.toAdd) he
    norm_num [oneZ] at e
  have hinf : Infinite K := Infinite.of_injective _
    (show Function.Injective (fun y : Z => i (1,y)) from fun _ _ e => congrArg Prod.snd (hi e))
  refine ⟨K,_,inferInstance,hinf,i.comp (MonoidHom.inl G Z),_,hi.comp (by intro a b h; exact congrArg Prod.fst h),hu,?_⟩
  intro F _ _ f x
  obtain ⟨hs',hv⟩ := hh _ f
  have h₀ : f (i (1,oneZ)) = 1 := hs' _ ⟨1,.inl rfl,rfl⟩
  have he : (f.comp i).comp (MonoidHom.inl G Z) = 1 := by
    apply MonoidHom.eq_of_eqOn_dense hS
    intro g hg
    have e := hs' _ ⟨g,.inr hg,rfl⟩
    change f (i (g,oneZ)) = 1 at e
    rw [show (g,oneZ) = (g,1)*(1,oneZ) by simp,map_mul,map_mul,h₀,mul_one] at e
    exact e
  have e : f.comp i = 1 := by
    apply MonoidHom.ext
    rintro ⟨g,k⟩
    have h₁ : f (i (g,1)) = 1 := DFunLike.congr_fun he g
    have hv' : (g,k) = (g,1) * (1,oneZ) ^ k.toAdd := by
      ext <;> simp [oneZ]
    rw [MonoidHom.comp_apply,hv',map_mul,map_zpow,map_mul,map_zpow,h₁,h₀]
    simp
  rw [hv e]; rfl

end ProfiniteFibres
