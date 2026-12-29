module
public import Mathlib.GroupTheory.PushoutI
public import Proofs.Scaling

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Monoid Function
universe u
variable (G H : Type u) [Group G] [Group H]

def family : Bool → Type u
  | false => G
  | true => H

instance familyGroup (i : Bool) : Group (family G H i) := by
  cases i
  · exact (inferInstance : Group G)
  · exact (inferInstance : Group H)

variable {G H} {B : Type u} [Group B] (l : B →* G) (r : B →* H)

def legs : (b : Bool) → B →* family G H b
  | false => l
  | true => r

abbrev Amalgam := PushoutI (legs l r)

def first : G →* Amalgam l r := PushoutI.of (φ := legs l r) false
def second : H →* Amalgam l r := PushoutI.of (φ := legs l r) true

theorem amalgam_edge (b : B) : first l r (l b) = second l r (r b) :=
  (PushoutI.of_apply_eq_base (φ := legs l r) false b).trans
    (PushoutI.of_apply_eq_base (φ := legs l r) true b).symm

theorem legs_injective (hl : Injective l) (hr : Injective r) :
    ∀ i, Injective (legs l r i) := by
  rintro (_|_)
  · exact hl
  · exact hr

theorem first_injective (hl : Injective l) (hr : Injective r) : Injective (first l r) :=
  PushoutI.of_injective (legs_injective l r hl hr) false

theorem second_injective (hl : Injective l) (hr : Injective r) : Injective (second l r) :=
  PushoutI.of_injective (legs_injective l r hl hr) true

def CH := Adjustment l r (first l r) (second l r)
variable {K : Type*} [Group K]

def maps (p : G →* K) (q : H →* K) : (i : Bool) → family G H i →* K
  | false => p
  | true => q

theorem universal (p : G →* K) (q : H →* K) (he : p.comp l = q.comp r) :
    ∃ f : Amalgam l r →* K, f.comp (first l r) = p ∧ f.comp (second l r) = q := by
  have he' : ∀ i, (maps p q i).comp (legs l r i) = p.comp l := by
    rintro (_|_)
    · rfl
    · exact he.symm
  refine ⟨PushoutI.lift _ _ he',?_,?_⟩
  · exact MonoidHom.ext (fun x => PushoutI.lift_of _ _ he' (i := false) x)
  · exact MonoidHom.ext (fun x => PushoutI.lift_of _ _ he' (i := true) x)

theorem glue_zero (p : Dual G) (q : Dual H) (hp : QM 0 p) (hq : QM 0 q)
    (he : p.comp (push l) = q.comp (push r)) :
    ∃ u : Dual (Amalgam l r), QM 0 u ∧ u.comp (push (first l r)) = p ∧
        u.comp (push (second l r)) = q := by
  have hh : (character p hp).comp l = (character q hq).comp r := by
    ext x
    simpa [character] using DFunLike.congr_fun he (atom x)
  obtain ⟨f,hf,hg⟩ := universal l r _ _ hh
  refine ⟨evaluate f,eval_zero _,dual_ext ?_,dual_ext ?_⟩
  · intro x
    simp only [LinearMap.comp_apply,push_atom,eval_atom,← MonoidHom.comp_apply,hf]
    rfl
  · intro x
    simp only [LinearMap.comp_apply,push_atom,eval_atom,← MonoidHom.comp_apply,hg]
    rfl

theorem gluing_of_adjustment {l : B →* G} {r : B →* H}
    (h : CH l r) : Gluing l r (first l r) (second l r) := by
  intro d hd p q hp hq he
  rcases hd.eq_or_lt with h0|hpos
  · subst d; exact glue_zero _ _ p q hp hq he
  · exact glue_pos h hpos p q hp hq he


variable {D : Type u} [Group D]
def unitMap : PUnit.{u+1} →* D := 1

abbrev DoubleFree (D : Type u) [Group D] := Amalgam (unitMap (D := D)) unitMap (H := D)

def in₁ : D →* DoubleFree D := first unitMap unitMap
def in₂ : D →* DoubleFree D := second unitMap unitMap

theorem in₁_injective : Injective (in₁ (D := D)) :=
  first_injective _ _ (injective_of_subsingleton _) (injective_of_subsingleton _)

theorem signed {d : ℝ} (hd : 0 ≤ d) {p : Dual D} (hp : QM d p)
    (h : CH (unitMap (D := D)) (unitMap (D := D))) :
    ∃ t : Dual (DoubleFree D), QM d t ∧ t.comp (push in₁) = p ∧ t.comp (push in₂) = -p := by
  apply gluing_of_adjustment h d hd p (-p) hp hp.neg
  apply dual_ext
  intro x
  simp [unitMap,hp.one]

end DiagonalAmalgam
