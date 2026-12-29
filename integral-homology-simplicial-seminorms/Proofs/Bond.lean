module

public import Proofs.Centers
public import Proofs.Independent
public import Proofs.MarkedMap

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

open scoped Classical BigOperators
noncomputable section

variable {E G : Type} [Group E] [Group G] {e : E →* G} {A : Subgroup E} {n : ℕ}

def vanishes (A : Subgroup E) (f : C E n) := ∀ t, (∀ i, t i ∈ A) → f t = 0

theorem vanishes_marked (hn : 1 ≤ n) {f : C E n} (h : marked A f) : vanishes A f :=
  fun t ht => h t ⟨0,hn⟩ (fun i _ => ht i)

/-- The data used in a single gluing step. -/
structure Bond (e : E →* G) (A : Subgroup E) where
  parts : Bool → Subgroup G
  inj : Function.Injective e
  ran : e.range = parts false
  edge : A.map e = mid parts
  free : FreePair parts
  malnormal : mal parts

namespace Bond
variable (B : Bond e A) {x y : G} {a : E} {f : C E n}

theorem mem (a : E) : e a ∈ B.parts false := B.ran ▸ (show e a ∈ e.range from ⟨_,rfl⟩)

theorem mid_iff (a : E) : e a ∈ mid B.parts ↔ a ∈ A := by
  rw [← B.edge]
  exact ⟨fun ⟨_,h,he⟩ => B.inj he ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem lift_sel (hx : y ∈ sel B.parts x) : ∃ a, e a = y := by
  have h := sel_sub hx
  rwa [← B.ran] at h

def pick (x : G) : Finset E :=
  ((sel_fin B.free B.malnormal x).preimage B.inj.injOn).toFinset

theorem mem_pick : a ∈ B.pick x ↔ e a ∈ sel B.parts x := by simp [pick]

theorem pick_ne (x : G) : (B.pick x).Nonempty := by
  obtain ⟨y,hy⟩ := sel_ne B.free x
  obtain ⟨a,rfl⟩ := B.lift_sel hy
  exact ⟨_,B.mem_pick.mpr hy⟩

theorem pick_eq (a : E) : B.pick (e a) = {a} := by
  ext b
  rw [B.mem_pick,sel_center (B.mem _) B.free,Set.mem_singleton_iff,Finset.mem_singleton]
  exact B.inj.eq_iff

theorem pick_ext (he : sel B.parts x = sel B.parts y) : B.pick x = B.pick y := by
  ext a
  rw [B.mem_pick,B.mem_pick,he]

theorem pick_mul (a : E) (h : y ∈ sel B.parts x) : e a * y ∈ sel B.parts (e a*x) :=
  sel_left (B.mem a) h

def onChoices (a : E) (x : G) : ↥(B.pick x) ≃ ↥(B.pick (e a*x)) where
  toFun b := ⟨a*b,B.mem_pick.mpr (by rw [map_mul];exact B.pick_mul a (B.mem_pick.mp b.property))⟩
  invFun b := ⟨a⁻¹*b,B.mem_pick.mpr (by simpa using B.pick_mul a⁻¹ (B.mem_pick.mp b.property))⟩
  left_inv b := by ext; simp
  right_inv b := by ext; simp

def term (f : C E n) : C G n := fun t => average f (B.pick ∘ t)

theorem term_alt (ha : alt f) : alt (B.term f) :=
  fun t σ => average_alt ha (B.pick ∘ t) σ

theorem term_sep (ha : alt f) {t : Fin n → G} (h : B.term f t ≠ 0) : sep B.parts t :=
  fun _ _ he => (average_alt ha).no_repeat (B.pick ∘ t) h (B.pick_ext he)

theorem term_inv (hi : invariant f) (a : E) (t : Fin n → G) :
    B.term f (fun i => e a*t i) = B.term f t := by
  symm
  exact Fintype.expect_equiv (Equiv.piCongrRight (fun i => B.onChoices a (t i))) _ _
    (fun y => (hi a (fun i => (y i).val)).symm)

theorem term_restrict (f : C E n) (t : Fin n → E) : B.term f (e ∘ t) = f t := by
  refine average_const (fun _ => B.pick_ne _) ?_
  intro u hu
  have h : u=t := by
    funext i
    simpa [B.pick_eq] using hu i
  rw [h]

theorem term_visible (ha : alt f) (hi : invariant f) (hv : vanishes A f)
    {t : Fin n → G} (h : B.term f t ≠ 0) : visible B.parts t := by
  refine ⟨B.term_sep ha h,fun x hx => ?_⟩
  rw [← B.ran] at hx
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨u,hu,hu'⟩ := average_witness h
  by_contra! h'
  apply hu'
  rw [← hi a⁻¹]
  exact hv _ fun i => (B.mid_iff _).mp (by simpa using h' i _ (B.mem_pick.mp (hu i)))

theorem term_strong (ha : alt f) (hi : invariant f) (hv : marked A f)
    {t : Fin n → G} (h : B.term f t ≠ 0) : strong B.parts t := by
  refine ⟨B.term_sep ha h,fun x hx k => ?_⟩
  rw [← B.ran] at hx
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨u,hu,hu'⟩ := average_witness h
  by_contra! h'
  apply hu'
  rw [← hi a⁻¹]
  exact hv _ k fun i he => (B.mid_iff _).mp (by simpa using h' i he _ (B.mem_pick.mp (hu i)))

end Bond
end
end ZeroSeminorm.Diagonal.Amalgam
