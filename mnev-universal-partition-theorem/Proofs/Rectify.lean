module

public import Proofs.Implicit
public import Proofs.Rational

@[expose] public noncomputable section

namespace Mnev
open Mnev.Interval
variable {S I : Type} {B C : Seed S}

def RegularOn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Seed S) (s : X → S) (x : X) :=
  ∀ g, B g → AnalyticAt ℝ (fun u => g (s u)) x

lemma Rat.regular {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : X → S} {x : X} {f : S → ℝ} (h : Rat B f)
    (an : RegularOn B s x) : AnalyticAt ℝ (fun u => f (s u)) x := by
  induction h with
  | source h => exact an _ h
  | one => exact analyticAt_const
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | div _ _ h u v => exact u.div v (h (s x))

lemma Rat.sum [Fintype I] (f : I → S → ℝ) (h : ∀ i, Rat B (f i)) :
    Rat B (fun s => ∑ i, f i s) := by
  classical
  suffices ∀ t : Finset I, Rat B (fun s => ∑ i ∈ t, f i s) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Rat.zero (B := B))
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

structure Coordinates (B C : Seed S) (r : S → I → ℝ) : Prop where
  subset : ∀ f, B f → C f
  rat : ∀ i, Rat C (fun s => r s i)
  onto : ∀ s w, ∃ t, agree B s t ∧ r t = w
  unique : ∀ s t, agree B s t → r s = r t → agree C s t
  smooth : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] (s : X → S) (x : X),
    RegularOn B s x → (∀ i, AnalyticAt ℝ (fun u => r (s u) i) x) → RegularOn C s x

lemma Coordinates.step {r : S → I → ℝ} (h : Coordinates B C r)
    {z : S → ℝ} (k : IntervalStep C z) :
    ∃ r' : S → Option I → ℝ, Coordinates B (extend C z) r' := by
  classical
  obtain ⟨J,f,α,β,ha,hb,cuts⟩ := k
  let := Fintype.ofFinite J
  let a (s : S) (i : J) := α i s
  let b (s : S) (i : J) := β i s
  have admissible (s : S) : region (a s) (b s) (z s) :=
    (cuts s _).mp ⟨s,fun _ _ => rfl,rfl⟩
  let t (s : S) := flatten (a s) (b s) (z s)
  let r' (s : S) (i : Option I) := Option.elim i (t s) (r s)
  have old : ∀ g, C g → extend C z g := fun _ h => .inl h
  have va {s u : S} (e : agree C s u) : a s = a u := funext fun i => (ha i).equal e
  have vb {s u : S} (e : agree C s u) : b s = b u := funext fun i => (hb i).equal e
  refine ⟨r',fun _ q => old _ (h.subset _ q),?_,?_,?_,?_⟩
  · rintro (_|i)
    · apply (Rat.source (B := extend C z) (f := z) (.inr rfl)).sub
      apply Rat.sum (fun i s => slope (a s) (b s) (z s) i)
      intro i
      exact ((hb i).mono old).div (((ha i).mono old).add (((hb i).mono old).mul
        (.source (.inr rfl)))) (fun s => (admissible s i).ne')
    exact (h.rat i).mono old
  · intro s w
    obtain ⟨v,e,w'⟩ := h.onto s (fun i => w (some i))
    obtain ⟨l,u,g⟩ := Interval.onto (admissible v) (w none)
    obtain ⟨v',eq,j⟩ := (cuts v l).mpr u
    refine ⟨v',fun i hi => (e i hi).trans (eq i (h.subset i hi)),?_⟩
    funext i
    cases i with
    | none =>
      change flatten (a v') (b v') (z v') = _
      rw [← va eq,← vb eq,j,g]
    | some i => exact ((h.rat i).equal eq).symm.trans (congrFun w' i)
  · intro s u e wr
    have d := h.unique s u e (funext fun i => congrFun wr (some i))
    rintro p (g|g)
    · exact d _ g
    subst p
    have w : flatten (a s) (b s) (z s) = flatten (a u) (b u) (z u) := congrFun wr none
    have p := admissible s
    rw [va d,vb d] at w p
    exact Interval.unique p (admissible u) w
  intro X _ _ _ _ s x q an
  have e := h.smooth s x q (fun i => an (some i))
  rintro p (g|g)
  · exact e _ g
  subst p
  exact Interval.analytic (a ∘ s) (b ∘ s) (z ∘ s) x
    (fun i => (ha i).regular e) (fun i => (hb i).regular e) (fun u => admissible (s u)) (an none)

lemma Adds.rectify (h : Adds B C) : ∃ I : Type, Finite I ∧ ∃ r : S → I → ℝ, Coordinates B C r := by
  induction h with
  | refl =>
    refine ⟨Empty,inferInstance,fun _ _ => 0,fun _ q => q,fun i => i.elim,?_,fun _ _ e _ => e,?_⟩
    · exact fun s _ => ⟨s,fun _ _ => rfl,funext (fun i => i.elim)⟩
    intro X _ _ _ _ _ _ q _
    exact q
  | step _ q ih =>
    obtain ⟨I,_,r,e⟩ := ih
    exact ⟨Option I,inferInstance,e.step q⟩

end Mnev
