module

public import Proofs.ScaledAction

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P B : Type} [Group P] [Group B] {p : P →* B} {t : P →* Torus}
  {φ : B →* MulAut RankFour}

open SemidirectProduct

variable {α : P →* MulAut A} {U : Subgroup (Ext α)}

def abelianOrbit {H : Type} [Group H] (x : H) : Prop :=
  ∀ y, x * (y*x*y⁻¹) = (y*x*y⁻¹) * x

lemma orbit_map {H G : Type} [Group H] [Group G] {K : Subgroup G}
    (f : H →* G) (hf : ∀ y ∈ K, ∃ z, f z = y)
    {x : H} (hx : abelianOrbit x) (y : G) (hy : y ∈ K) :
    f x * (y*f x*y⁻¹) = (y*f x*y⁻¹) * f x := by
  obtain ⟨z,rfl⟩ := hf _ hy
  simpa only [map_mul,map_inv] using congrArg f (hx z)

lemma commutator_fixed {x : U} (hx : abelianOrbit x) (a : A) :
    α (down U x) (a ^ scale U * (α (down U x) (a ^ scale U))⁻¹) =
      a ^ scale U * (α (down U x) (a ^ scale U))⁻¹ := by
  have he := congrArg Subtype.val (hx (up U a))
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,up_val] at he
  let z := inl (φ:=α) (a ^ scale U)
  have e : inl (φ:=α) (a ^ scale U * (α (down U x) (a ^ scale U))⁻¹) =
      z * x.val * z⁻¹ * x.val⁻¹ := by
    rw [map_mul,map_inv,down_at,← conjugate_inl]
    unfold z; group
  apply inl_injective (φ:=α)
  rw [down_at,← conjugate_inl,← down_at U x,e]
  change x.val * (z*x.val*z⁻¹*x.val⁻¹) * x.val⁻¹ = _
  rw [← mul_assoc,he]; unfold z; group

variable [IsMulTorsionFree A] [Nontrivial A]

include hd in
lemma scalar_trivial [U.FiniteIndex] {x : U} (hx : abelianOrbit x) {u : Torus}
    (hs : α (down U x) = d u) : u = 1 := by
  obtain ⟨a,ha⟩ := exists_ne (1:A)
  have hb : a ^ scale U ≠ 1 :=
    fun e => ha (pow_left_injective (scale_ne U) (e.trans (one_pow _).symm))
  have he := commutator_fixed hx a
  rw [hs] at he
  by_cases h : d u (a ^ scale U) = a ^ scale U
  · exact scalar_fixed hd hb h
  exact scalar_fixed hd (mt mul_inv_eq_one.mp (Ne.symm h)) he

lemma intrinsic (hp : Function.Surjective p) (hb : TrivialRadical B)
    (ht : TrivialRadical t.ker) : PreservesFibre (act hd r p t φ) := by
  intro γ K L _ e x hx
  have ho : abelianOrbit (e x) := by
    intro w
    obtain ⟨w,rfl⟩ := e.surjective w
    have hh : down K (w*x*w⁻¹) = 1 := by simp [hx]
    simpa only [map_mul,map_inv] using congrArg e (fibre_commute K hx hh)
  let f := p.comp (down L)
  have : f.range.FiniteIndex := Input.finite_image p hp _
  have he : p (down L (e x)) = 1 :=
    hb f.range _ ⟨e x,rfl⟩ (orbit_map f (fun _ h => h) ho)
  have hk : down L (e x) ∈ t.ker :=
    scalar_trivial hd ho (MulEquiv.ext (pure hd he))
  have hh : (⟨down L (e x),hk⟩ : t.ker) = 1 := by
    apply ht ((down L).range.comap t.ker.subtype) _ ⟨e x,rfl⟩
    intro z hz
    exact Subtype.ext (orbit_map (K:=(down L).range) (down L) (fun _ h => h) ho z hz)
  exact congrArg Subtype.val hh

end ProfiniteFibres.Dilation
