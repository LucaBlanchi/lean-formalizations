module

public import Proofs.Signal
public import Proofs.FamilyLift

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Diagonal Digits
open scoped Classical commutatorElement
noncomputable section

variable {E K ι : Type} [Group E] [Group K]

theorem countable_multiple (ι E : Type) [Group E] [Countable ι] [Countable E] :
    Countable (Multiple ι E) := by
  let L : List (ι × E) → Multiple ι E := fun l => (l.map fun p => inc p.1 p.2).prod
  have H : Function.Surjective L := by
    intro x
    induction x using Monoid.CoprodI.induction_on with
    | one => exact ⟨[],rfl⟩
    | of i a => exact ⟨[(i,a)],mul_one _⟩
    | mul x y hx hy =>
      obtain ⟨l,rfl⟩ := hx
      obtain ⟨m,rfl⟩ := hy
      exact ⟨l++m,by simp [L]⟩
  exact H.countable

/-- The two words per index are fixed independently of the markers
selected later, and of the unknown two-generated overgroup. -/
theorem appointments (ι E : Type) [Group E] [Countable ι] [Countable E] :
    ∃ r s : ι → FTwo, ∀ a b : ι → E,
    ∃ K : Type, ∃ _ : Group K, ∃ π : FTwo →* K, Function.Surjective π ∧
    ∃ j : Multiple ι E →* K, Nonempty (Bridge j) ∧ ∀ i : ι,
      π (r i) = j (inc i (a i)) ∧ π (s i) = j (inc i (b i)) := by
  let D := Multiple ι E
  let _ : Countable D := countable_multiple _ _
  obtain ⟨l,hl⟩ := Countable.exists_injective_nat (D ⊕ ι × Bool)
  refine ⟨fun i => word (l (.inr (i,false))),fun i => word (l (.inr (i,true))),?_⟩
  intro a b
  let assignments : (D ⊕ ι × Bool) → D :=
    Sum.elim id fun p => if p.2 then inc p.1 (b p.1) else inc p.1 (a p.1)
  let P := Function.extend l assignments (fun _ => 1)
  have he (v) : P (l v) = assignments v := hl.extend_apply assignments _ v
  obtain ⟨K,g,π,hπ,j,_,hj,hj'⟩ := coded P (fun u => ⟨l (.inl u),he _⟩)
  exact ⟨K,g,π,hπ,j,hj,fun i => by simp [hj',he,assignments]⟩

abbrev Index {κ : Type} (J : κ → Type) := ℕ × ℕ × (Σ t, Bool → J t)

variable {κ : Type} {J : κ → Type} [∀ t, Group (J t)]
    (r s : Index J → FTwo)

def curve (i : Index J) : Bar.C (J i.2.2.1) 2 :=
  mark (FreeGroup.lift i.2.2.2 (r i)) (FreeGroup.lift i.2.2.2 (s i))

def trial (i : Index J) : Bar.C (J i.2.2.1) 3 :=
  if h : ∃ v, Bar.bd _ 2 v = curve r s i then h.choose else 0

def fee (i : Index J) : ℕ := (i.2.1 + 1) * (⌈‖trial r s i‖⌉₊ + 1)

theorem cheap (t : κ) (u : K →* J t) (π : FTwo →* K) (k n : ℕ)
    (w : Bar.C K 3) (hw : Bar.bd K 2 w =
      mark (π (r (k,n,⟨t,fun z => u (π (FreeGroup.of z))⟩)))
        (π (s (k,n,⟨t,fun z => u (π (FreeGroup.of z))⟩)))) :
    ∃ v : Bar.C (J t) 3, Bar.bd _ 2 v = Bar.induced u 2 (Bar.bd K 2 w) ∧
      (n+1 : ℝ) * (‖v‖ + 1) ≤ (fee r s (k,n,⟨t,fun z => u (π (FreeGroup.of z))⟩) : ℝ) := by
  let i : Index J := (k,n,⟨t,fun z => u (π (FreeGroup.of z))⟩)
  have hu : FreeGroup.lift i.2.2.2 = u.comp π :=
    FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  have he : Bar.induced u 2 (Bar.bd K 2 w) = curve r s i := by
    rw [hw,map_mark,curve,hu];rfl
  have H : ∃ v, Bar.bd _ 2 v = curve r s i := ⟨Bar.induced u 3 w, (Bar.induced_bd _ _).symm.trans he⟩
  refine ⟨trial r s i,?_,?_⟩
  · rw [he,trial,dite_eq_left H];exact H.choose_spec
  · change _ ≤ (fee r s i : ℝ)
    rw [fee,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.le_ceil _) _) (by positivity)

end
end ZeroSeminorm.Obstruction
