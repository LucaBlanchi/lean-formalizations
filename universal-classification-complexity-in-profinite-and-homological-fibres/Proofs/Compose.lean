module

public import Proofs.Wires

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
open Tape
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [Tape X] [Tape Y] [Tape Z]

open Port

/-- Two disjoint copies allow independent predicates to be pasted. -/
def paste (p : A → Prop) (q : B → Prop) (x : A × B × ℤ) :=
  if x.2.2 = 0 then p x.1 else q x.2.1

@[simp] lemma paste_left (p : A → Prop) (q : B → Prop) (x : A) :
    paste p q (left A B x) ↔ p x := by simp [paste]
@[simp] lemma paste_right (p : A → Prop) (q : B → Prop) (y : B) :
    paste p q (right A B y) ↔ q y := by simp [paste]

lemma Runs.comp {f : X → Y} {g : Y → Z} (hg : Runs g) (hf : Runs f) :
    Runs (fun x => g (f x)) := by
  obtain ⟨d,hd,ed⟩ := hf
  obtain ⟨e,he,ee⟩ := hg
  let L := left d.B e.B
  let R := right d.B e.B
  let b : Wire (d.B × e.B × ℤ) := ⟨Raw Y,L.comp d.stop,R.comp e.start⟩
  let w := Sum.elim (fun i => (d.w i).map L)
    (Sum.elim (fun i => (e.w i).map R) (fun _ : Unit => b))
  let c : Diagram X Z := ⟨_,_,w,L.comp d.start,R.comp e.stop⟩
  have inv (P : c.B → Prop) : c.Inv P ↔ d.Inv (fun x => P (L x)) ∧
      e.Inv (fun y => P (R y)) ∧ ∀ y, P (L (d.stop y)) ↔ P (R (e.start y)) := by
    constructor
    · intro h
      refine ⟨fun i => (Wire.map_holds _ _ P).mp (h (.inl i)),
        fun i => (Wire.map_holds _ _ P).mp (h (.inr (.inl i))),fun y => ?_⟩
      have hh : P ((L.comp d.stop) y) ↔ P ((R.comp e.start) y) := h (.inr (.inr ())) y
      rwa [comp_app,comp_app] at hh
    · rintro ⟨h,k,hk⟩ (i|i|_)
      · exact (Wire.map_holds _ _ P).mpr (h i)
      · exact (Wire.map_holds _ _ P).mpr (k i)
      · change ∀ y : Raw Y, P ((L.comp d.stop) y) ↔ P ((R.comp e.start) y)
        intro y
        rw [comp_app,comp_app,hk]
  refine ⟨c,fun P hp x => ?_,fun p => ?_⟩
  · obtain ⟨hx,hy,hxy⟩ := (inv P).mp hp
    change P ((L.comp d.start) _) ↔ P ((R.comp e.stop) _)
    rw [comp_app,comp_app]
    exact (hd _ hx x).trans ((hxy _).trans (he _ hy _))
  obtain ⟨p₁,h₁,l₁,r₁⟩ := ed (fun y => p (g y))
  obtain ⟨p₂,h₂,l₂,r₂⟩ := ee p
  refine ⟨paste p₁ p₂,(inv _).mpr ?_,?_,?_⟩
  · have hl : (fun x => paste p₁ p₂ (L x)) = p₁ := funext fun _ => propext (paste_left ..)
    have hr : (fun y => paste p₁ p₂ (R y)) = p₂ := funext fun _ => propext (paste_right ..)
    exact ⟨hl.symm ▸ h₁,hr.symm ▸ h₂,fun y =>
      (paste_left ..).trans ((r₁ y).trans ((l₂ y).symm.trans (paste_right ..).symm))⟩
  · intro x
    change paste p₁ p₂ ((L.comp d.start) x) ↔ _
    rw [comp_app]
    exact (paste_left ..).trans (l₁ x)
  · intro z
    change paste p₁ p₂ ((R.comp e.stop) z) ↔ _
    rw [comp_app]
    exact (paste_right ..).trans (r₂ z)

lemma Runs.carry {f : X → Y} (hf : Runs f) (Z : Type) [Tape Z] :
    Runs (fun x : Z × X => (x.1,f x.2)) := by
  obtain ⟨d,hd,ed⟩ := hf
  let e : Diagram (Z × X) (Z × Y) := ⟨Raw Z × d.B,d.ι,fun i => (d.w i).carry (Raw Z),
    (Port.id (Raw Z)).prod d.start,(Port.id (Raw Z)).prod d.stop⟩
  refine ⟨e,fun P hp x => ?_,fun p => ?_⟩
  · have h : d.Inv (fun b => P (pack x.1,b)) :=
      fun i => (Wire.carry_holds _ P).mp (hp i) _
    change P (((Port.id _).prod d.start) (pack x.1,pack x.2)) ↔
      P (((Port.id _).prod d.stop) (pack x.1,pack (f x.2)))
    rw [prod_app,prod_app,id_app]
    exact hd _ h _
  choose q h l r using fun z : Z => ed (fun y => p (z,y))
  let P (x : Raw Z × d.B) := ∃ z, pack z = x.1 ∧ q z x.2
  refine ⟨P,fun i => (Wire.carry_holds _ P).mpr ?_,?_,?_⟩
  · intro a b
    exact exists_congr fun z => and_congr_right fun _ => h z i b
  · rintro ⟨x,y⟩
    change P (((Port.id _).prod d.start) (x,y)) ↔ _
    rw [prod_app,id_app,mark_prod]
    exact exists_congr fun z => and_congr_right fun _ => l z y
  · rintro ⟨x,y⟩
    change P (((Port.id _).prod d.stop) (x,y)) ↔ _
    rw [prod_app,id_app,mark_prod]
    exact exists_congr fun z => and_congr_right fun _ => r z y

end ProfiniteFibres.Machine
