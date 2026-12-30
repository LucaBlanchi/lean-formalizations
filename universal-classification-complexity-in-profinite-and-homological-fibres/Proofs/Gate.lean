module

public import Proofs.GateMove

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Gate
variable {G U : Type} [Group G] [Group U] (J : Subgroup G) (f : U →* G)

abbrev Sym (G : Type) := Equiv.Perm (State G × Bool)

def flip (x : State G × Bool) :=
  (x.1,if marked J x.1 then !x.2 else x.2)

def test : Sym G where
  toFun := flip J
  invFun := flip J
  left_inv x := by simp [flip]; split <;> simp
  right_inv x := by simp [flip]; split <;> simp

def act : G →* Sym G where
  toFun x := {
    toFun p := (scale x p.1,p.2)
    invFun p := (scale x⁻¹ p.1,p.2)
    left_inv _ := by simp [scale]
    right_inv _ := by simp [scale] }
  map_one' := Equiv.ext fun _ => by simp [scale]
  map_mul' := fun x y => Equiv.ext fun _ => by simp [scale,mul_assoc]

lemma central (x : G) : test J * act x = act x * test J ↔ x ∈ J := by
  constructor
  · intro h
    have e := congrArg Prod.snd (Equiv.congr_fun h ((1,true,0),false))
    by_contra hn
    simp [act,test,flip,scale,marked,hn] at e
  intro hx
  apply Equiv.ext
  rintro ⟨⟨g,b,k⟩,s⟩
  simp [act,test,flip,scale,marked,J.mul_mem_cancel_left hx]
  congr 1

lemma implement [Countable G] (g : U →* G) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ u, f u ∈ J ↔ g u ∈ J) :
    ∃ t : Sym G, test J * t = t * test J ∧ ∀ u, MulAut.conj t (act (f u)) = act (g u) := by
  obtain ⟨e,he,hs⟩ := relabel J f g hf hg h
  let t := Equiv.prodCongr e (Equiv.refl Bool)
  refine ⟨t,?_,?_⟩
  · apply Equiv.ext
    rintro ⟨x,b⟩
    simp [test,flip,t,he]
  · intro u
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
    apply Equiv.ext
    rintro ⟨x,b⟩
    simp [act,t,hs]

end Gate

end ProfiniteFibres.Machine
