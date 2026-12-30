module

public import Proofs.PowerProperty
public import Proofs.Vertical

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical

variable {A M : Type} [Group A] [AddCommGroup M] {m n : ℕ}

def Inverts (A M : Type) [Group A] [AddCommGroup M] (n m : ℕ) :=
  ∀ f : Raw A M, Cycle n f →
    (∃ g, Cycle n g ∧ Exact n (f-m • g)) ∧ (Exact n (m • f) → Exact n f)

lemma inv_coeff (u : M →+ M) (hu : ∀ a, m • u a = a) : Inverts A M n m := by
  intro f hf
  have inv : ∀ f : Raw A M, m • post u f = f := fun f => funext (fun l => hu (f l))
  have hi : ∀ f : Raw A M, Invariant f → Invariant (post u f) := by
    intro g hg a
    change res (a * ·) (post u g) = _
    rw [← post_res,hg.eq]
  have hp : ∀ {k} (f : Raw A M), Pure k f → Pure k (post u f) := by
    intro k g hg l hl; rw [post_app,hg l hl,map_zero]
  constructor
  · refine ⟨post u f,⟨hp f hf.1,hi _ hf.2.1,show d _ = _ by
      rw [← post_d,hf.eq,map_zero]⟩,?_⟩
    rw [inv,sub_self]; exact Exact.zero
  rintro ⟨g,hg,hg',hg0,he⟩
  refine ⟨post u g,hp _ hg,hi _ hg',by rw [post_app,hg0,map_zero],?_⟩
  change d _ = _
  rw [← post_d,show d g = _ from he,map_nsmul,inv]

lemma inv_group {B : Type} [CommGroup B] {r : ℕ} (h : Power B M r)
    (u : B →* B) (hu : ∀ a, u a ^ m = a) : Inverts B M (n+1) m := by
  intro f hf
  have he := ((h _ _ hf).1 m).restr u
  rw [map_sub,map_nsmul,raised,res_res,show (powMonoidHom (α:=B) m) ∘ u = id from
    funext hu,res_id,pow_succ,mul_nsmul] at he
  refine ⟨⟨_,(hf.restr u).smul (m^n),he⟩,?_⟩
  intro k
  have e := (k.restr u).smul (m^n)
  rw [map_nsmul,← mul_nsmul,Nat.mul_comm,mul_nsmul] at e
  simpa using he.add e

variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M}

lemma VCycle.divide (hp : Function.Surjective p) (h : Inverts p.ker M n m)
    {f : Raw G M} (hf : VCycle p n f) :
    ∃ g, VCycle p n g ∧ ∃ b, KFixed p b ∧ d b = f - m • g := by
  obtain ⟨u,hu,hu'⟩ := (h _ hf.back).1
  obtain ⟨b,hb,he⟩ := hf.slide hp
  obtain ⟨a,_,ha,_,ha'⟩ := hu'
  refine ⟨_,VCycle.pull hp hu,b + res (retract p hp) a,?_,?_⟩
  · intro c; rw [map_add,hb c,KFixed.pull hp ha c]
  rw [map_add,he,← res_d,show d a = _ from ha',map_sub,map_nsmul]
  abel

lemma VCycle.cancel (hp : Function.Surjective p) (h : Inverts p.ker M (n+1) m)
    {f b : Raw G M} (hf : VCycle p (n+1) f) (hb : KFixed p b) (he : d b = m • f) :
    ∃ a, KFixed p a ∧ d a = f := by
  apply hf.exact hp
  apply (h _ hf.back).2
  refine ⟨crop (n+1) (res p.ker.subtype b),pure_crop _ _,?_,by simp [crop],?_⟩
  · intro a; funext l
    simp only [pre,crop,List.length_map,show res p.ker.subtype b (l.map (a * ·)) = _ from congrFun (hb.back.eq a) l]
  change d _ = _
  rw [crop_d,← res_d,he,map_nsmul]
  apply (pure_crop _ _).eq (hf.back.1.smul _)
  intro l hl; simp [crop,hl]

end ProfiniteFibres.Ordinary
