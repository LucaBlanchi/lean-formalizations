module
public import Proofs.Pencil.Joint
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem match_map {X Y : Type} [Finite X] (g h : X → Y)
    (e : ∀ i j, g i = g j ↔ h i = h j) :
    ∃ T : Equiv.Perm Y, ∀ i, T (g i) = h i := by
  let f := fun a : Set.range g => h (Set.rangeSplitting g a)
  have he : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    simpa only [Set.apply_rangeSplitting] using (e _ _).mpr hab
  obtain ⟨T,ht⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective he
  refine ⟨T,fun i => (ht ⟨g i,i,rfl⟩).trans ?_⟩
  exact (e _ _).mp (Set.apply_rangeSplitting g ⟨g i,i,rfl⟩)

def ray (K : Type) [Field K] [Module K V] (v : V) := Submodule.span K {v}
abbrev Rays (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Set.range (ray K (V := V))
def line (K : Type) [Field K] [Module K V] (v : V) : Rays K V := ⟨ray K v,v,rfl⟩

theorem line_smul {a : K} (ha : a ≠ 0) (v : V) : line K (a • v) = line K v :=
  Subtype.ext (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) v)

theorem line_zero (v : V) : line K v = line K (0 : V) ↔ v = 0 := by
  simp [line,ray]

theorem line_mem {v x : V} (hv : v ≠ 0) : v ∈ ray K x ↔ line K v = line K x := by
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact line_smul (by intro h; simp [h] at hv) _
  intro e
  have he : ray K v = ray K x := congrArg Subtype.val e
  rw [← he]
  exact Submodule.mem_span_singleton_self v

theorem lift_perm [Finite V] [FiniteDimensional K V] (T : Equiv.Perm (Rays K V))
    (h0 : T (line K 0) = line K 0) :
    ∃ f : V ≃ V, Homogeneous K f ∧ ∀ x, line K (f x) = T (line K x) := by
  have he (r : Rays K V) : ∃ U : V ≃ₗ[K] V, ∀ x, line K x = r → line K (U x) = T r := by
    obtain ⟨a,ha⟩ := r.property
    have ea : line K a = r := Subtype.ext ha
    obtain ⟨b,hb⟩ := (T r).property
    have eb : line K b = T r := Subtype.ext hb
    by_cases hz : a = 0
    · subst a
      exact ⟨LinearEquiv.refl _ _,fun x hx => by simpa [← ea,h0] using hx⟩
    have hb' : b ≠ 0 := by
      intro h
      rw [h] at eb
      exact hz ((line_zero a).mp (ea.trans (T.injective (eb.symm.trans h0.symm))))
    obtain ⟨U,hu⟩ := pivot_one (K := K) hz hb'
    refine ⟨U,fun x hx => ?_⟩
    have hn : x ≠ 0 := by
      intro h; subst x; exact hz ((line_zero a).mp (ea.trans hx.symm))
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp ((line_mem hn).mpr (hx.trans ea.symm))
    rw [map_smul,line_smul (by intro h; simp [h] at hn),hu,eb]
  choose U hu using he
  let f := fun x => U (line K x) x
  have h (x : V) : line K (f x) = T (line K x) := hu _ x rfl
  have hi : Function.Injective f := by
    intro x y heq
    have hxy := T.injective ((h x).symm.trans ((congrArg (line K) heq).trans (h y)))
    unfold f at heq
    rw [hxy] at heq
    exact (U _).injective heq
  refine ⟨Equiv.ofBijective f hi.bijective_of_finite,?_,h⟩
  intro t x
  change U _ (t • x) = t • U _ x
  by_cases ht : t = 0
  · simp [ht]
  rw [line_smul ht,map_smul]

def Thin (b : Net K V W) := ∀ l, l ≠ 0 → ∃ v, radical (b l) = ray K v

def assigned {b : Net K V W} (h : Thin b) (l : W) : Rays K V :=
  if hl : l = 0 then line K 0 else line K (h l hl).choose

theorem assigned_mem {b : Net K V W} (h : Thin b) (l : W) (x : V) :
    x ∈ (assigned h l).val ↔ if l = 0 then x = 0 else x ∈ radical (b l) := by
  by_cases hl : l = 0
  · simp [assigned,hl,line,ray]
  rw [assigned,dite_eq_right hl,ite_eq_right hl]
  exact iff_of_eq (congrArg (fun S : Submodule K V => x ∈ S) (h l hl).choose_spec.symm)

theorem matched [Finite V] [Finite W] [FiniteDimensional K V] {b c : Net K V W}
    (hb : Thin b) (hc : Thin c) (h : Aligned b c) :
    ∃ f : V ≃ V, Matches b c f := by
  have he (l m : W) : assigned hb l = assigned hb m ↔ assigned hc l = assigned hc m := by
    obtain ⟨T,ht,hu⟩ := h l m
    have e (k : W) (hi : iso (b k) (c k) T) (x : V) :
        T x ∈ (assigned hc k).val ↔ x ∈ (assigned hb k).val := by
      rw [assigned_mem,assigned_mem,hi.rad]
      simp
    constructor
    · intro he
      apply Subtype.ext
      ext y
      obtain ⟨x,rfl⟩ := T.surjective y
      rw [e l ht,e m hu,he]
    intro he
    apply Subtype.ext
    ext x
    rw [← e l ht,← e m hu,he]
  obtain ⟨T,ht⟩ := match_map _ _ he
  obtain ⟨f,hf,hs⟩ := lift_perm T (by simpa [assigned] using ht 0)
  refine ⟨f,hf,fun l x => ?_⟩
  by_cases hl : l = 0
  · simp [hl,rad_iff]
  by_cases hx : x = 0
  · simp [hx,hf.zero]
  have hn : f x ≠ 0 := by rw [← hf.zero]; exact f.injective.ne hx
  rw [(hb l hl).choose_spec,(hc l hl).choose_spec,line_mem hx,line_mem hn,hs]
  have hh := ht l
  simp only [assigned,hl,↓reduceDIte] at hh
  rw [← hh,T.injective.eq_iff]

end WordTests.Pencil
