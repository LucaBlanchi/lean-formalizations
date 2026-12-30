module

public import Proofs.CubeInvariant
public import Proofs.CubeScalar

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
open ProfiniteFibres.Dilation ProfiniteFibres.Affine
variable {A : Type} [CommGroup A] {j : RankFour →* A} {m : ℕ}

open SemidirectProduct
variable {B D : Type} [Group B] [Group D] {α : B →* MulAut A}

def Similar (j : RankFour →* A) (α : B →* MulAut A) (t : B →* Torus) :=
  ∀ (m : ℕ) [NeZero m] (hm : m.Coprime q) (v : ModVec A m), Standard v j →
    ∀ x : B, Multiplier (α x) (planeForm v Sum.inl) ((character hm (t x) : ZMod m)^2) ∧
      Multiplier (α x) (planeForm v Sum.inr) ((character hm (t x) : ZMod m)^2)

lemma cyclic_torsion [IsMulTorsionFree A] (h : Localized j)
    (r : B →* D) (t : D →* Torus) (hc : Similar j α (t.comp r))
    (w : B) (hw : ∀ a, α w a = a^2) : CyclicTorsion (r.comp (rightHom (φ:=α))) := by
  intro l hl hl' k _
  let m := l^k
  have : NeZero m := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hm : m.Coprime q := hl'.pow_left _
  have hm' : m.Coprime 4 := (hm.of_dvd_right (show 2 ∣ q by decide)).pow_right 2
  have : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow l hl
    (by intro h; subst l; revert hl'; decide) k
  let χ := (powMonoidHom (α:=(ZMod m)ˣ) 4).comp ((character hm).comp t)
  let p := r.comp (rightHom (φ:=α))
  let U := χ.ker.comap p
  have hχ : χ.ker.FiniteIndex := by infer_instance
  have hU : U.FiniteIndex := by infer_instance
  refine ⟨χ,hχ,?_,hU,?_⟩
  · let e := QuotientGroup.quotientKerEquivRange χ
    exact isCyclic_of_injective e.toMonoidHom e.injective
  obtain ⟨v,hv⟩ := reduction h hm
  let i : A →* U := inl.codRestrict U (by
    intro a; change χ (r (rightHom (inl a : Ext α))) = 1
    rw [rightHom_inl,map_one,map_one])
  let N := scale U
  have hN := scale_ne U
  let x : U := ⟨inr w ^ N,U.normalCore_le (U.normalCore.pow_index_mem _)⟩
  have hx (a : A) : x*i a = i (a^(2^N))*x := by
    apply Subtype.ext
    change (inr w : Ext α)^N * inl a = inl (a^(2^N)) * inr w ^ N
    rw [← mul_inv_eq_iff_eq_mul,conjugate_inl,← map_pow,right_inr,map_pow α,pow_apply hw]
  have : Module.Injective ℤ (AddCircle (1:ℚ)) := (Module.Baer.of_divisible _).injective
  apply volume_torsion hm' (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hN) i (fun _ => rfl) x hx
    _ (lattice_power h (MonoidHom.id A) Function.injective_id) _ _ _ (frame hv)
  rotate_left
  · intro y
    obtain ⟨hf,hg⟩ := hc m hm v hv y.val.right
    refine ⟨_,?_,hf,hg⟩
    rw [← pow_mul,← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (show χ (p y.val) = 1 from y.property)
  intro a
  apply Subtype.ext
  change r (rightHom (inl a : Ext α)) = 1
  rw [rightHom_inl,map_one]

end Chains
end ProfiniteFibres.Ordinary
