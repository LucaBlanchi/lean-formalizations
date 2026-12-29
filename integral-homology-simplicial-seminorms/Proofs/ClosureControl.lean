module

public import Proofs.PairControl
public import Proofs.Star

@[expose] public section

namespace ZeroSeminorm.FiniteControl

open Filter Diagonal Diagonal.Amalgam
open scoped Classical
noncomputable section

variable {ι : Type} {L : Filter ι} {K : ι → Type} [∀ i, Group (K i)]
  {A B G T H : Type} [Group A] [Group B] [Group G] [Group T] [Group H]
  {f : ∀ i, G → K i}

def Lifts (L : Filter ι) (f : ∀ i, G → K i) (x : A →* G) : Prop :=
  ∃ g, Tracks L (fun i => f i ∘ x) g

theorem Lifts.pre {x : A →* G} (h : Lifts L f x) (t : B →* A) :
    Lifts L f (x.comp t) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨fun i => (g i).comp t,fun b => hg (t b)⟩

theorem Local.finite (hf : Local L f) [Group.IsFinitelyPresented A] (x : A →* G) :
    Lifts L f x := of_fp L _ (hf.comp x)

theorem Lifts.product [Group.FG A] {x y z : A →* G} (hx : Lifts L f x) (hy : Lifts L f y)
    (hf : Local L f) (hc : ∀ a b, Commute (x a) (y b))
    (hz : ∀ a, z a = x a * y a) : Lifts L f z := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  have he : ∀ᶠ i in L, ∀ a b, Commute (X i a) (Y i b) := by
    apply commute
    intro a b
    filter_upwards [hX a,hY b,hf.commute (hc a b)] with i hi hj hk
    rw [hi,hj]
    exact hk
  let Z (i : ι) := if h : ∀ a b, Commute (X i a) (Y i b) then together (X i) (Y i) h else 1
  refine ⟨Z,fun a => ?_⟩
  filter_upwards [he,hX a,hY a,hf (x a) (y a)] with i hi ha hb hd
  unfold Z
  rw [dite_eq_left hi,Function.comp_apply,hz,hd]
  exact congrArg₂ (·*·) ha hb

theorem Lifts.double (hf : Local L f) (z : Double A →* G)
    (h : ∀ t : Bool, Lifts L f (z.comp (inc t))) : Lifts L f z := by
  unfold Lifts at h
  choose X hX using h
  let g (i : ι) : Double A →* K i := Monoid.CoprodI.lift fun t => X t i
  refine ⟨g,fun a => ?_⟩
  change a ∈ agreement (hf.comp z) g
  induction a using Monoid.CoprodI.induction_on with
  | one => exact Subgroup.one_mem _
  | mul _ _ h₁ h₂ => exact Subgroup.mul_mem _ h₁ h₂
  | of t a =>
    change ∀ᶠ i in L, g i (inc t a) = f i (z (inc t a))
    filter_upwards [hX t a] with i hi
    unfold g inc
    rw [Monoid.CoprodI.lift_of]
    exact hi

variable {σ : Type} [DecidableEq σ]

abbrev coord (a : σ) : A →* (σ → A) := MonoidHom.mulSingle (fun _ => A) a

def mask (s : Finset σ) : (σ → A) →* (σ → A) where
  toFun x a := if a ∈ s then x a else 1
  map_one' := by ext a; simp
  map_mul' x y := by ext a; by_cases h : a ∈ s <;> simp [h]

theorem Lifts.pi [Finite σ] [Group.FG A] (hf : Local L f) (z : (σ → A) →* G)
    (h : ∀ a, Lifts L f (z.comp (coord a))) : Lifts L f z := by
  let := Fintype.ofFinite σ
  have aux (s : Finset σ) : Lifts L f (z.comp (mask s)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,fun x => ?_⟩
      have he : mask (∅ : Finset σ) x = 1 := by ext; simp [mask]
      filter_upwards [hf.unit] with i hi
      rw [Function.comp_apply,MonoidHom.comp_apply,he,map_one,hi]
      rfl
    | @insert a s ha ih =>
      apply Lifts.product ((h a).pre (Pi.evalMonoidHom (fun _ => A) a)) ih hf
      · intro x y
        change Commute (z (coord a (x a))) (z (mask s y))
        apply Commute.map
        show coord a (x a) * mask s y = mask s y * coord a (x a)
        ext b
        by_cases hb : b = a
        · subst b; simp [coord,mask,ha]
        · simp [coord,mask,hb]
      · intro x
        change z (mask (insert a s) x) = z (coord a (x a)) * z (mask s x)
        rw [← map_mul]
        apply congrArg z
        ext b
        by_cases hb : b = a
        · subst b; simp [coord,mask,ha]
        · simp [coord,mask,hb]
  have he : z.comp (mask Finset.univ) = z := by
    ext x
    apply congrArg z
    ext
    simp [mask]
  rw [← he]
  exact aux _

end
end ZeroSeminorm.FiniteControl
