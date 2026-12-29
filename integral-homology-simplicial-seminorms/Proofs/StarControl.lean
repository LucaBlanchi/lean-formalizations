module

public import Proofs.AmalgamControl

@[expose] public section

namespace ZeroSeminorm.FiniteControl

open Filter Diagonal Diagonal.Amalgam
open scoped Classical
noncomputable section

variable {ι : Type} {L : Filter ι} {K : ι → Type} [∀ i, Group (K i)]
  {E G T J : Type} [Group E] [Group G] [Group T] [Group J]
  {f : ∀ i, G → K i}

abbrev slot (a : I) (b : Bool) : Double E →* Q (Double E) :=
  (coord a).comp (coord b)

theorem slot_comm (a : I) (b : Bool) (x y : Double E) :
    Commute (slot a b x) (slot a (!b) y) := by
  show slot a b x * slot a (!b) y = slot a (!b) y * slot a b x
  funext j k
  by_cases hj : j = a
  · subst j
    cases b <;> cases k <;> simp [slot,coord]
  · simp [slot,coord,hj]

theorem slot_prod (a : I) (b : Bool) (x : Double E) :
    slot a b x * slot a (!b) x = edge a x := by
  funext j k
  by_cases hj : j = a
  · subst j
    cases b <;> cases k <;> simp [slot,coord,edge]
  · simp [slot,coord,hj,edge]

theorem center [Group.FG E] (hE : commutator E = ⊤) (hs : Splits E)
    (hf : Local L f) (z : Q (Double E) →* G)
    (h : ∀ a, Lifts L f (z.comp (edge a))) : Lifts L f z := by
  have := fg_double (A:=E)
  apply Lifts.pi hf
  intro a
  apply Lifts.pi hf
  intro b
  apply Lifts.double hf
  intro c
  obtain ⟨d,hd⟩ := h a
  refine coordinate hE hs _ ((z.comp (slot a (!b))).comp (inc c)) ?_ hf
    (fun i => (d i).comp (inc c)) ?_
  · intro x y
    exact (slot_comm a b (inc c x) (inc c y)).map z
  · intro x
    change ∀ᶠ i in L, d i (inc c x) = f i (z (slot a b (inc c x)) * z (slot a (!b) (inc c x)))
    simp only [← map_mul,slot_prod]
    exact hd _

/-- Which edge maps are already controlled by finitely presented leaves? -/
structure Bound (e : Q (Double E) →* T) (s : Set I) : Prop where
  fg : Group.FG T
  edgeLift : ∀ {ι : Type} (L : Filter ι) {K : ι → Type} [∀ i, Group (K i)]
    {G : Type} [Group G] {f : ∀ i, G → K i}, Local L f → ∀ (z : T →* G) (a : I), a ∈ s →
    Lifts L f ((z.comp e).comp (edge a))
  assemble : ∀ {ι : Type} (L : Filter ι) {K : ι → Type} [∀ i, Group (K i)]
    {G : Type} [Group G] {f : ∀ i, G → K i}, Local L f → ∀ (z : T →* G),
    Lifts L f (z.comp e) → Lifts L f z

theorem Bound.empty [Group.FG E] : Bound (MonoidHom.id (Q (Double E))) ∅ := by
  have := fg_double (A:=E)
  constructor
  · infer_instance
  · intro ι L K _ G _ f hf z a ha
    exact (Set.notMem_empty a ha).elim
  · intro ι L K _ G _ f hf z h
    exact h

theorem Bound.attach_leaf [Group.FG E] [Group.IsFinitelyPresented J] {e : Q (Double E) →* T}
    {s : Set I} (h : Bound e s) (a : I) (v : Double E →* J) :
    Bound (attach e a v) (insert a s) := by
  let u := e.comp (edge a)
  have := fg_double (A:=E)
  have := h.fg
  have := fp_fg (G:=J)
  constructor
  · exact fg_join u v
  · intro ι L K _ G _ f hf z b hb
    rcases hb with (rfl|hb)
    · have he : (z.comp (attach e b v)).comp (edge b) = (z.comp (guest u v)).comp v := by
        apply MonoidHom.ext
        intro x
        exact congrArg z (matching u v x)
      rw [he]
      exact (hf.finite _).pre _
    · exact h.edgeLift L hf (z.comp (enter u v)) b hb
  · intro ι L K _ G _ f hf z hz
    exact Lifts.joining u v hf z (h.assemble L hf (z.comp (enter u v)) hz) (hf.finite _)

theorem Bound.finished [Group.FG E] {e : Q (Double E) →* T}
    (h : Bound e Set.univ) (hE : commutator E = ⊤) (hs : Splits E) :
    Group.IsFinitelyPresented T := by
  have := h.fg
  apply fp
  intro ι L K _ f hf
  apply h.assemble L hf (MonoidHom.id T)
  apply center hE hs hf
  exact fun a => h.edgeLift L hf (MonoidHom.id T) a (Set.mem_univ _)

def targetFP {A B : Type} [Group A] [Group B] (_ : A →* B) :=
  Group.IsFinitelyPresented B

set_option maxHeartbeats 800000 in
theorem finite_star [Group.FG E] (hE : commutator E = ⊤) (hs : Splits E)
    {J : I → Type} [∀ i, Group (J i)] [∀ i, Group.IsFinitelyPresented (J i)]
    (v : ∀ i, Double E →* J i) : targetFP (star v) := by
  have h : Bound (star v) (insert 2 (insert 1 (insert 0 ∅))) :=
    (((Bound.empty.attach_leaf 0 (v 0)).attach_leaf 1 (v 1)).attach_leaf 2 (v 2))
  have he : ((insert 2 (insert 1 (insert 0 ∅))) : Set I) = Set.univ := by
    ext x
    fin_cases x <;> simp
  rw [he] at h
  exact h.finished hE hs

end
end ZeroSeminorm.FiniteControl
