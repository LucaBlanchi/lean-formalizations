module

public import Proofs.Irreducible

@[expose] public noncomputable section

namespace ProfiniteFibres

def area (x y : Plane) := x.toAdd 0 * y.toAdd 1 - x.toAdd 1 * y.toAdd 0

def Special {G : Type} [Group G] (σ : G →* MulAut Plane) :=
  ∀ w x y, area (σ w x) (σ w y) = area x y

lemma Line.special (n : ℕ) : Special (Line.sigma n) := by
  intro w
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    intro x y
    cases i <;> simp [sigma,gen,integral,area,shift_apply,leg_apply] <;> ring
  | inv_of i h =>
    intro x y
    simpa using (h (sigma n (FreeGroup.of i)⁻¹ x) (sigma n (FreeGroup.of i)⁻¹ y)).symm
  | mul u v ha hb => simp [ha,hb]

lemma Rigid.pull {G H : Type} [Group G] [Group H]
    {σ : H →* MulAut Plane} (hr : Rigid σ) (f : G ≃* H) :
    Rigid (σ.comp f.toMonoidHom) := by
  intro W _ p q _ _ T ht hT
  have hh (g : W →* G) [g.range.FiniteIndex] :
      (f.toMonoidHom.comp g).range.FiniteIndex := by
    rw [MonoidHom.range_comp]
    exact Subgroup.FiniteIndex.map_of_surjective _ f.surjective
  obtain ⟨c,hc⟩ := hr W (f.toMonoidHom.comp p) (f.toMonoidHom.comp q) (hh p) (hh q) T ht hT
  refine ⟨f.symm c,?_⟩
  intro w
  apply f.injective
  simpa [MulAut.conj_apply] using hc w

theorem representation (Y : Type) [Finite Y] (hy : 3 ≤ Nat.card Y) :
    ∃ σ : FreeGroup Y →* MulAut Plane, Special σ ∧ Rigid σ := by
  let _ := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card] at hy
  let n := Fintype.card Y - 1
  have hn : 2 ≤ n := by omega
  let e : Y ≃ Option (Fin n) := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_fin]; omega)
  let f := FreeGroup.freeGroupCongr e
  exact ⟨_,fun w => Line.special n (f w),(Line.scheme hn).rigid.pull f⟩

theorem word_data {X : Type} [Nontrivial X] [Finite X] (S : Set (FreeGroup X)) [Finite S]
    (hc : Function.Injective (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)))
    (hi : Invisible (PresentedGroup S)) :
    ∃ σ : Double (FreeGroup X) →* MulAut Plane, Special σ ∧ GoodCodes S hc hi σ := by
  have hx : 1 < Nat.card X := Finite.one_lt_card
  obtain ⟨σ,hs,hr⟩ := representation (X ⊕ X) (by rw [Nat.card_sum]; omega)
  exact ⟨_,fun w => hs (free_equiv X w),conditional S hc hi _ (hr.pull (free_equiv X))⟩

end ProfiniteFibres
