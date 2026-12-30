module

public import Proofs.LocalExact
public import Proofs.Localized

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {A M : Type} [CommGroup A] [AddCommGroup M] {n : ℕ}
open ProfiniteFibres.Dilation
variable {A' : Type} [CommGroup A'] [IsMulTorsionFree A']
  {j : RankFour →* A'} (h : Localized j)
  (p : A →* A') (hp : Function.Injective p)

lemma integral_power (p : A →* RankFour) (hp : Function.Injective p) : Power A M 4 := by
  let f := plane_equiv.toMonoidHom.comp ((MonoidHom.fst Plane Plane).comp p)
  let g := plane_equiv.toMonoidHom.comp ((MonoidHom.snd Plane Plane).comp p)
  let x := MonoidHom.fst Axis Axis
  let y := MonoidHom.snd Axis Axis
  refine coordinates [x.comp f,y.comp f,x.comp g,y.comp g] ?_
  intro a ha
  apply hp
  rw [map_one]
  apply Prod.ext
  · apply plane_equiv.injective
    rw [Prod.fst_one,map_one]
    exact Prod.ext (ha (x.comp f) (by simp)) (ha (y.comp f) (by simp))
  apply plane_equiv.injective
  rw [Prod.snd_one,map_one]
  exact Prod.ext (ha (x.comp g) (by simp)) (ha (y.comp g) (by simp))

include h hp in
lemma finite_block (S : Finset A) : ∃ U : Subgroup A, (∀ a ∈ S, a ∈ U) ∧ Power U M 4 := by
  choose n a ha using fun x => h.clear (p x)
  let k := S.sup n
  let f := (powMonoidHom (q^k)).comp p
  let U := j.range.comap f
  let g : U →* j.range := (f.comp U.subtype).codRestrict _ (fun x => x.property)
  let e := MonoidHom.ofInjective h.inj
  refine ⟨U,?_,integral_power (e.symm.toMonoidHom.comp g) ?_⟩
  · intro x hx
    refine ⟨a x ^ (q^(k-n x)),?_⟩
    change j _ = p x ^ q^k
    rw [map_pow,← ha,← pow_mul,← pow_add,Nat.add_sub_of_le (Finset.le_sup (f:=n) hx)]
  apply e.symm.injective.comp
  intro x y he
  exact Subtype.ext (hp (pow_left_injective (power_ne k) (congrArg Subtype.val he)))

include h hp in
theorem lattice_power [Solves M] : Power A M 4 := by
  intro n f hf
  constructor
  · intro m
    apply local_exact ((hf.1.res _).sub (hf.1.smul _))
    intro S
    obtain ⟨U,hU,hu⟩ := finite_block (M:=M) h p hp S
    refine ⟨U,hU,?_⟩
    rw [map_sub,map_nsmul]
    have he : res U.subtype (raised m f) = raised m (res U.subtype f) := by
      rw [raised,raised,res_res,res_res]
      exact congrArg (fun r : U → A => res r f) (funext fun x => (map_pow U.subtype x m).symm)
    unfold raised at he
    rw [he]
    exact (hu n _ (hf.restr _)).1 m
  intro hn
  apply local_exact hf.1
  intro S
  obtain ⟨U,hU,hu⟩ := finite_block (M:=M) h p hp S
  exact ⟨U,hU,(hu n _ (hf.restr _)).2 hn⟩

end ProfiniteFibres.Ordinary
