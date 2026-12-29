module
public import Proofs.RFCore

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Stacks
variable {X : Type}

def clip (A : Set X) (p : Equiv.Perm X) (x : A) : A :=
  if h : p x.val ∈ A then ⟨_,h⟩ else x

theorem clip_sq (A : Set X) (p : Equiv.Perm X) (hp : p * p = 1) :
    Involutive (clip A p) := by
  intro x
  have he : p (p x.val) = x.val := DFunLike.congr_fun hp _
  apply Subtype.ext
  by_cases h : p x.val ∈ A
  · simp [clip,h,he,x.property]
  · simp [clip,h]

def localized (A : Set X) (p : Equiv.Perm X) (hp : p * p = 1) : Equiv.Perm A :=
  Involutive.toPerm _ (clip_sq A p hp)

def visits (f : I → Equiv.Perm X) (w : List I) (x : X) : Set X :=
  (fun l : List I => (l.map f).prod x) '' {l | l ∈ w.tails}

omit [Fintype I] in
theorem visits_self (f : I → Equiv.Perm X) (w : List I) (x : X) :
    x ∈ visits f w x := ⟨[],by simp,rfl⟩

omit [Fintype I] in
theorem clipped_path (f : I → Equiv.Perm X) (hf : ∀ i, f i * f i = 1)
    (w : List I) (A : Set X) (x : A) (h : visits f w x.val ⊆ A) :
    (((w.map fun i => localized A (f i) (hf i)).prod) x).val = (w.map f).prod x.val := by
  induction w with
  | nil => rfl
  | cons i l ih =>
    have hh : visits f l x.val ⊆ A := by
      rintro _ ⟨a,ha,rfl⟩
      exact h ⟨a,by change a ∈ (i::l).tails; rw [List.tails_cons]; exact List.mem_cons_of_mem _ ha,rfl⟩
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    let y := (l.map (fun i => localized A (f i) (hf i))).prod x
    have e : y.val = (l.map f).prod x.val := ih hh
    have hy : (f i) y.val ∈ A := by
      rw [e]
      exact h ⟨i::l,by simp,rfl⟩
    change (clip A (f i) y).val = _
    simp [clip,hy]
    exact e

theorem clip_comm {p q : Equiv.Perm X} (hp : p * p = 1) (hq : q * q = 1)
    (h : Commute p q) {A : Set X}
    (ht : ∀ x ∈ A, p (q x) ∈ A ↔ p x ∈ A ∧ q x ∈ A) :
    Commute (localized A p hp) (localized A q hq) := by
  apply Equiv.Perm.ext
  intro x
  change clip A p (clip A q x) = clip A q (clip A p x)
  have he : q (p x.val) = p (q x.val) := DFunLike.congr_fun h.eq.symm _
  apply Subtype.ext
  by_cases a : p x.val ∈ A <;> by_cases b : q x.val ∈ A <;>
    simp [clip,a,b,he,ht _ x.property]

def box (V : Set (Store X)) : Set (Store X) := {s | ∀ a, s a ∈ (fun v => v a) '' V}

theorem finite_box [Finite X] (V : Set (Store X)) (h : V.Finite) : (box V).Finite := by
  let A (a : X) := (fun v => v a) '' V
  have hf (a : X) : Finite (A a) := (h.image _).to_subtype
  exact Finite.of_injective (fun s : box V => fun a => (⟨s.val a,s.property a⟩ : A a))
    (fun s t he => Subtype.ext (funext fun a => congrArg Subtype.val (congrFun he a)))

theorem box_comm (R : X → X → Prop) (sym : ∀ x y, R x y → R y x) (V : Set (Store X))
    (x y : X) (h : R x y) :
    Commute (localized (box V) (toggle R x) (invol _ _))
      (localized (box V) (toggle R y) (invol _ _)) := by
  by_cases e : x = y
  · subst y; exact Commute.refl _
  apply clip_comm _ _ (Stacks.commute R sym x y h)
  intro s hs
  change step R x (step R y s) ∈ box V ↔ step R x s ∈ box V ∧ step R y s ∈ box V
  have hx : step R x (step R y s) x = step R x s x := by
    rw [step,unchanged R x y s (.inr h)]
    simp [step,e]
  have hy : step R x (step R y s) y = step R y s y := by simp [step,Ne.symm e]
  constructor
  · intro hm
    constructor
    · intro a
      by_cases ha : a = x
      · subst a;rw [← hx];exact hm x
      · simpa [step,ha] using hs a
    · intro a
      by_cases ha : a = y
      · subst a;rw [← hy];exact hm y
      · simpa [step,ha] using hs a
  · rintro ⟨h1,h2⟩ a
    by_cases ha : a = x
    · subst a;rw [hx];exact h1 x
    · simpa [step,ha] using h2 a

theorem detect_word [Finite X] {R : X → X → Prop} (sym : ∀ x y, R x y → R y x)
    (w : List X) (h : ¬ Erases R w) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : X → H), (∀ i, f i * f i = 1) ∧
      (∀ i j, R i j → Commute (f i) (f j)) ∧ (w.map f).prod ≠ 1 := by
  have hn : (w.map (toggle R)).prod ≠ 1 := fun e => h (Stacks.reduction sym w e)
  obtain ⟨u,hu⟩ : ∃ u, (w.map (toggle R)).prod u ≠ u := by
    by_contra! hh
    exact hn (Equiv.ext hh)
  let V := visits (toggle R) w u
  have hf : V.Finite := (List.finite_toSet _).image _
  have : Finite (box V) := finite_box V hf
  let z : box V := ⟨u,fun i => ⟨_,visits_self _ _ _,rfl⟩⟩
  let f := fun i => localized (box V) (toggle R i) (invol _ _)
  refine ⟨Equiv.Perm (box V),inferInstance,inferInstance,f,
    fun i => Equiv.ext (clip_sq _ _ (invol R i)),box_comm R sym V,?_⟩
  intro he
  have e := clipped_path (toggle R) (invol R) w (box V) z
    (fun v hv i => ⟨v,hv,rfl⟩)
  change ((w.map f).prod z).val = (w.map (toggle R)).prod u at e
  rw [he] at e
  exact hu e.symm

end
end SpectralRadii.Walk
