module

public import Proofs.Orbits

@[expose] public noncomputable section

namespace NonNormalTower

open Classical

variable {B Γ X Y : Type} [Group B] [Group Γ] {p : ℕ}

structure Respects (α : Motion B X) (β : Motion B Y) where
  e : X ≃ Y
  apply : ∀ g x, e (α g x) = β g (e x)

namespace Respects

variable {α : Motion B X} {β : Motion B Y} (f : Respects α β)

def symm : Respects β α where
  e := f.e.symm
  apply g y := f.e.injective (by simp [apply])

def restrict (ι : Γ →* B) : Respects (α.comp ι) (β.comp ι) where
  e := f.e
  apply g x := f.apply (ι g) x

def onOrbits : Orbits α → Orbits β :=
  Quotient.lift (fun x => cls β (f.e x)) (by
    rintro x _ ⟨g, rfl⟩
    rw [f.apply, cls_move])

def equiv : Orbits α ≃ Orbits β where
  toFun := f.onOrbits
  invFun := f.symm.onOrbits
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ y => exact congrArg (cls α) (f.e.symm_apply_apply y)
  right_inv := by
    intro y
    induction y using Quotient.inductionOn with
    | _ x => exact congrArg (cls β) (f.e.apply_symm_apply x)

lemma compatible (p : ℕ) (φ : Height B) (x : X) :
    rank p φ β (f.e x) = rank p φ α x := by
  simp [rank, ← f.apply]

lemma same_value (p : ℕ) (φ : Height B) (u : Orbits α) :
    rank p φ β (f.equiv u).out = rank p φ α u.out := by
  have he : cls β (f.e u.out) = cls β (f.equiv u).out := by
    rw [cls_out]
    exact congrArg f.equiv (cls_out u)
  obtain ⟨g,hg⟩ := (same_iff _ _ _).mp he
  rw [← hg, rank_move, compatible]

include f in
lemma mass (p : ℕ) (b : Bool) (φ : Height B) [Finite X] [Finite Y] :
    contribution p b φ α = contribution p b φ β := by
  unfold contribution
  let := Fintype.ofFinite (Orbits α)
  let := Fintype.ofFinite (Orbits β)
  apply Fintype.prod_equiv f.equiv
  intro u; rw [f.same_value]

end Respects

def cosets (H : Subgroup Γ) : Motion Γ (Γ ⧸ H) := MulAction.toPermHom _ _

def fix (α : Motion Γ X) (x : X) : Subgroup Γ where
  carrier := {g | α g x = x}
  mul_mem' {g h} hg hh := by
    change α g x = x at hg; change α h x = x at hh
    change α (g*h) x = x
    simp [hg,hh]
  one_mem' := by change α 1 x = x; simp
  inv_mem' {g} hg := by
    change α g x = x at hg
    change α g⁻¹ x = x
    simpa using (congrArg (α g⁻¹) hg).symm

lemma fix_iff (α : Motion Γ X) (x : X) (g h : Γ) :
    (↑g : Γ ⧸ fix α x) = ↑h ↔ α g x = α h x := by
  rw [QuotientGroup.eq]
  change α (g⁻¹*h) x = x ↔ _
  rw [← (α g).injective.eq_iff (a := α (g⁻¹*h) x)]
  simp [eq_comm]

def cosetEquiv (α : Motion Γ X) (x : X) (h : ∀ y, ∃ g, α g x = y) :
    Respects (cosets (fix α x)) α := by
  let e : (Γ ⧸ fix α x) → X := Quotient.lift (fun g => α g x)
    (fun g k hk => (fix_iff α x g k).mp (Quotient.sound hk))
  have hi : Function.Injective e := by
    intro a b
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b => exact (fix_iff _ _ a b).mpr
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨g,hg⟩ := h y
    exact ⟨↑g,hg⟩
  refine ⟨Equiv.ofBijective e ⟨hi,hs⟩, ?_⟩
  intro g a
  induction a using QuotientGroup.induction_on with
  | _ k =>
    change α (g*k) x = α g (α k x)
    simp

lemma normal_cosets (N : Subgroup Γ) [N.Normal] :
    cosets N = base (QuotientGroup.mk' N) := by
  ext g x
  induction x using QuotientGroup.induction_on with
  | _ k => rfl

end NonNormalTower
