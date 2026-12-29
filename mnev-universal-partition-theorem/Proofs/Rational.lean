module
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.NormNum

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace Mnev
variable {S T I J : Type}

abbrev Seed (S : Type) := (S → ℝ) → Prop

def family (f : S → I → ℝ) : Seed S := fun g => ∃ i, g = fun s => f s i

def extend (B : Seed S) (z : S → ℝ) : Seed S := fun g => B g ∨ g = z

def agree (B : Seed S) (s t : S) := ∀ g, B g → g s = g t

/-- Rational formulas defined everywhere on the given family (no poles). -/
inductive Rat (B : Seed S) : (S → ℝ) → Prop
  | source {f} (h : B f) : Rat B f
  | one : Rat B (fun _ => 1)
  | add {f g} (h : Rat B f) (k : Rat B g) : Rat B (fun s => f s + g s)
  | sub {f g} (h : Rat B f) (k : Rat B g) : Rat B (fun s => f s - g s)
  | mul {f g} (h : Rat B f) (k : Rat B g) : Rat B (fun s => f s * g s)
  | div {f g} (h : Rat B f) (k : Rat B g) (e : ∀ s, g s ≠ 0) : Rat B (fun s => f s / g s)

/-- A finite intersection of open half-lines, with rational dependence
on the previously adjoined variables. -/
def AffineCuts (B : Seed S) (P : S → ℝ → Prop) : Prop :=
  ∃ (I : Type), Finite I ∧ ∃ α β : I → S → ℝ, (∀ i, Rat B (α i)) ∧ (∀ i, Rat B (β i)) ∧
    ∀ s t, P s t ↔ ∀ i, 0 < α i s + β i s * t

def IntervalStep (B : Seed S) (z : S → ℝ) : Prop :=
  AffineCuts B (fun s u => ∃ t, agree B s t ∧ z t = u)

/-- Successively adjoining scalar open-interval variables. No unrecorded
restrictions on a fibre are allowed by the equivalence in AffineCuts. -/
inductive Adds (B : Seed S) : Seed S → Prop
  | refl : Adds B B
  | step {C} {z : S → ℝ} (h : Adds B C) (k : IntervalStep C z) : Adds B (extend C z)

variable {B C D : Seed S} {f g : S → ℝ}

lemma Rat.zero : Rat B (fun _ => 0) := by simpa using (Rat.one (B := B)).sub Rat.one
lemma Rat.two : Rat B (fun _ => 2) := by convert (Rat.one (B := B)).add Rat.one using 1; funext; norm_num
lemma Rat.three : Rat B (fun _ => 3) := by
  convert (Rat.two (B := B)).add Rat.one using 1; funext; norm_num

lemma Rat.neg (h : Rat B f) : Rat B (fun s => -f s) := by simpa using Rat.zero.sub h

lemma Rat.congr (h : Rat B f) (e : ∀ s, f s = g s) : Rat B g := funext e ▸ h

lemma Rat.map {A : Seed T} {g' : T → ℝ} (h : Rat A g') (p : S → T)
    (e : ∀ f, A f → Rat B (fun s => f (p s))) : Rat B (fun s => g' (p s)) := by
  induction h with
  | source h => exact e _ h
  | one => exact Rat.one
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | div _ _ h u v => exact u.div v (fun s => h (p s))

lemma Rat.change (h : Rat B f) (e : ∀ f, B f → Rat C f) : Rat C f := h.map id e

lemma Rat.mono (h : Rat B f) (e : ∀ f, B f → C f) : Rat C f :=
  h.change (fun i z => .source (e i z))

lemma Rat.equal {s t : S} (h : Rat B f) (u : agree B s t) : f s = f t := by
  induction h with
  | source h => exact u _ h
  | one => rfl
  | _ => simp_all

lemma AffineCuts.congr {P Q : S → ℝ → Prop} (h : AffineCuts B P)
    (e : ∀ s t, Q s t ↔ P s t) : AffineCuts B Q := by
  rwa [show Q = P from funext (fun s => funext (fun t => propext (e s t)))]

lemma AffineCuts.linear (a : Rat B f) (b : Rat B g) :
    AffineCuts B (fun s t => 0 < f s + g s * t) :=
  ⟨Unit,inferInstance,fun _ => f,fun _ => g,fun _ => a,fun _ => b,fun _ _ =>
    ⟨fun h _ => h,fun h => h ()⟩⟩

lemma AffineCuts.lower (a : Rat B f) : AffineCuts B (fun s t => f s < t) :=
  (AffineCuts.linear a.neg Rat.one).congr (by intro s t; constructor <;> intro <;> linarith)

lemma AffineCuts.upper (a : Rat B f) : AffineCuts B (fun s t => t < f s) :=
  (AffineCuts.linear a Rat.one.neg).congr (by intro s t; constructor <;> intro <;> linarith)

lemma AffineCuts.and {P Q : S → ℝ → Prop} (p : AffineCuts B P) (q : AffineCuts B Q) :
    AffineCuts B (fun s t => P s t ∧ Q s t) := by
  obtain ⟨I,_,a,b,u,v,z⟩ := p
  obtain ⟨J,_,a',b',u',v',z'⟩ := q
  exact ⟨I ⊕ J,inferInstance,Sum.elim a a',Sum.elim b b',Sum.rec u u',Sum.rec v v',
    fun s t => by simp [z,z']⟩

lemma AffineCuts.all [Finite I] {P : I → S → ℝ → Prop}
    (h : ∀ i, AffineCuts B (P i)) : AffineCuts B (fun s t => ∀ i, P i s t) := by
  choose J fi a b u v z using h
  refine ⟨Σ i, J i,inferInstance,fun e => a e.1 e.2,fun e => b e.1 e.2,
    fun e => u e.1 e.2,fun e => v e.1 e.2,?_⟩
  intro s t
  exact ⟨fun r e => (z _ s t).mp (r _) e.2,fun r i => (z i s t).mpr (fun j => r ⟨i,j⟩)⟩

lemma AffineCuts.imply {p : Prop} {P : S → ℝ → Prop} (h : p → AffineCuts B P) :
    AffineCuts B (fun s t => p → P s t) := by
  by_cases e : p
  · exact (h e).congr (by simp [e])
  exact (AffineCuts.linear (B := B) Rat.one Rat.zero).congr (by simp [e])

lemma IntervalStep.ofCuts {P : S → ℝ → Prop} (cuts : AffineCuts B P)
    (actual : ∀ s, P s (f s)) (wide : ∀ s t, P s t → ∃ s', agree B s s' ∧ f s' = t) :
    IntervalStep B f := by
  apply cuts.congr
  intro s t
  refine ⟨?_,wide s t⟩
  rintro ⟨v,e,rfl⟩
  obtain ⟨_,_,a,b,u,w,h⟩ := cuts
  rw [h]; intro i
  rw [(u i).equal e,(w i).equal e]
  exact (h v _).mp (actual v) i

lemma Adds.trans (h : Adds B C) (k : Adds C D) : Adds B D := by
  induction k with
  | refl => exact h
  | step _ e ih => exact ih.step e

def pull (p : S → T) (A : Seed T) : Seed S := fun g => ∃ f, A f ∧ g = fun s => f (p s)

lemma Rat.pullback {A : Seed T} {g : T → ℝ} (h : Rat A g) (p : S → T) :
    Rat (pull p A) (fun s => g (p s)) := h.map p fun f e => .source ⟨f,e,rfl⟩

lemma Adds.pullback {A A' : Seed T} (h : Adds A A') (p : S → T) (hp : Function.Surjective p) :
    Adds (pull p A) (pull p A') := by
  induction h with
  | refl => exact .refl
  | @step F z _ e ih =>
    have eq : pull p (extend F z) = extend (pull p F) (fun s => z (p s)) := by
      funext g
      apply propext
      constructor
      · rintro ⟨f,h|rfl,rfl⟩
        · exact .inl ⟨_,h,rfl⟩
        · exact .inr rfl
      rintro (⟨f,h,rfl⟩|rfl)
      · exact ⟨f,.inl h,rfl⟩
      exact ⟨_,.inr rfl,rfl⟩
    rw [eq]
    obtain ⟨I,fi,a,b,u,v,k⟩ := e
    apply ih.step
    refine ⟨I,fi,fun i s => a i (p s),fun i s => b i (p s),
      fun i => (u i).pullback p,fun i => (v i).pullback p,?_⟩
    intro s t
    rw [← k]
    constructor
    · rintro ⟨s',e',rfl⟩
      exact ⟨p s',fun f hf => e' _ ⟨f,hf,rfl⟩,rfl⟩
    rintro ⟨v,hv,rfl⟩
    obtain ⟨v',rfl⟩ := hp v
    exact ⟨v',by rintro _ ⟨f,hf,rfl⟩; exact hv f hf,rfl⟩

def collect (B : Seed S) (f : I → S → ℝ) : Seed S := fun g => B g ∨ ∃ i, f i = g

def prior (B : Seed S) (f : I → S → ℝ) (r : I → ℕ) (n : ℕ) : Seed S :=
  fun g => B g ∨ ∃ i, r i < n ∧ f i = g

lemma schedule [Fintype I] (B : Seed S) (f : I → S → ℝ) (r : I → ℕ)
    (inj : Function.Injective r) (step : ∀ i, IntervalStep (prior B f r (r i)) (f i)) :
    Adds B (collect B f) := by
  classical
  have go (n : ℕ) : Adds B (prior B f r n) := by
    induction n with
    | zero =>
      rw [show prior B f r 0 = B by ext; simp [prior]]
      exact .refl
    | succ n ih =>
      by_cases e : ∃ i, r i = n
      · obtain ⟨i,rfl⟩ := e
        have h : prior B f r (r i + 1) = extend (prior B f r (r i)) (f i) := by
          funext g
          apply propext
          constructor
          · rintro (p|⟨j,h,rfl⟩)
            · exact .inl (.inl p)
            by_cases z : r j = r i
            · exact .inr (congrArg f (inj z))
            exact .inl (.inr ⟨j,by omega,rfl⟩)
          rintro ((p|⟨j,h,rfl⟩)|rfl)
          · exact .inl p
          · exact .inr ⟨j,by omega,rfl⟩
          exact .inr ⟨i,by omega,rfl⟩
        rw [h]
        exact ih.step (step i)
      have h : prior B f r (n+1) = prior B f r n := by
        have hh (i : I) : r i < n + 1 ↔ r i < n := by
          have : r i ≠ n := fun h => e ⟨i,h⟩
          omega
        ext; simp [prior,hh]
      rwa [h]
  let n := Finset.univ.sup r + 1
  have hr (i : I) : r i < n := Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ _))
  have eq : collect B f = prior B f r n := by ext; simp [collect,prior,hr]
  rw [eq]; exact go n

end Mnev
