module

public import Proofs.Stable
public import Proofs.Rectify

@[expose] public noncomputable section

namespace Mnev
variable {N K E I S T : Type}

/-- Integer polynomials in the ambient coordinate functions. -/
inductive Poly (B : Seed S) : (S → ℝ) → Prop
  | source {f} (h : B f) : Poly B f
  | one : Poly B (fun _ => 1)
  | add {f g} (h : Poly B f) (k : Poly B g) : Poly B (fun s => f s + g s)
  | sub {f g} (h : Poly B f) (k : Poly B g) : Poly B (fun s => f s - g s)
  | mul {f g} (h : Poly B f) (k : Poly B g) : Poly B (fun s => f s * g s)

/-- Finite unions and intersections of polynomial sign conditions, without
projections or quantification over any real parameters. -/
inductive Semi (B : Seed S) : (S → Prop) → Prop
  | sign {f} (h : Poly B f) (w : Ordering) : Semi B (fun s => sgn (f s) = w)
  | all {I : Type} [Finite I] {p : I → S → Prop} (h : ∀ i, Semi B (p i)) :
      Semi B (fun s => ∀ i, p i s)
  | any {I : Type} [Finite I] {p : I → S → Prop} (h : ∀ i, Semi B (p i)) :
      Semi B (fun s => ∃ i, p i s)
  | both {p q} (h : Semi B p) (k : Semi B q) : Semi B (fun s => p s ∧ q s)

abbrev Inputs (N I : Type) := (N → ℝ) × (I → ℝ)
abbrev Plane (E : Type) := E → ℝ × ℝ

def productSeed (N I E : Type) : Seed (Inputs N I × Plane E) :=
  fun g => family (fun u => u.1.1) g ∨ family (fun u => u.1.2) g ∨ charts Prod.snd g

/-- Rational inverse with a positive polynomial denominator for each
input and auxiliary coordinate. -/
def Fraction (F : S → Plane E) (g : S → ℝ) :=
  ∃ n d, Poly (charts id) n ∧ Poly (charts id) d ∧ ∀ s, 0 < d (F s) ∧ n (F s) = g s * d (F s)

variable {B : Seed S} {A : Seed T}

lemma Poly.zero : Poly B (fun _ => 0) := by simpa using (Poly.one (B := B)).sub Poly.one

lemma Poly.pull {f : T → ℝ} (h : Poly A f) (p : S → T)
    (e : ∀ f, A f → B (fun s => f (p s))) : Poly B (fun s => f (p s)) := by
  induction h with
  | source h => exact .source (e _ h)
  | one => exact .one
  | add _ _ u v => exact .add u v
  | sub _ _ u v => exact .sub u v
  | mul _ _ u v => exact .mul u v

lemma Semi.congr {p q : S → Prop} (h : Semi B p) (e : ∀ s, p s ↔ q s) : Semi B q :=
  (funext fun s => propext (e s)) ▸ h

lemma Semi.eq {f g : S → ℝ} (h : Poly B f) (k : Poly B g) : Semi B (fun s => f s = g s) :=
  (Semi.sign (h.sub k) .eq).congr (by simp [sub_eq_zero])

lemma chambers [Finite E] (a b c : E) (χ : E → E → E → Ordering) :
    Semi (productSeed N I E) (fun u => Realizes a b c χ u.2) := by
  have x (i : E) : Poly (productSeed N I E) (fun u => (u.2 i).1) :=
    .source (.inr (.inr ⟨i,.inl rfl⟩))
  have y (i : E) : Poly (productSeed N I E) (fun u => (u.2 i).2) :=
    .source (.inr (.inr ⟨i,.inr rfl⟩))
  refine Semi.both ?_ (Semi.both ?_ (Semi.both ?_ ?_))
  · exact ((Semi.eq (x a) Poly.zero).both (Semi.eq (y a) Poly.zero)).congr (by simp [Prod.ext_iff])
  · exact ((Semi.eq (x b) Poly.one).both (Semi.eq (y b) Poly.zero)).congr (by simp [Prod.ext_iff])
  · exact ((Semi.eq (x c) Poly.zero).both (Semi.eq (y c) Poly.one)).congr (by simp [Prod.ext_iff])
  apply Semi.all; intro i
  apply Semi.all; intro j
  apply Semi.all; intro k
  exact .sign ((((x j).sub (x i)).mul ((y k).sub (y i))).sub
    (((y j).sub (y i)).mul ((x k).sub (x i)))) _

/-- Clear all poles along a coordinate map. The denominator is kept
positive even for division by a quantity of varying sign. -/
lemma Rat.positiveFraction {g : S → ℝ} (h : Rat B g) (w : S → T)
    (src : ∀ f, B f → ∃ p, Poly A p ∧ ∀ s, p (w s) = f s) :
    ∃ n d, Poly A n ∧ Poly A d ∧ ∀ s, 0 < d (w s) ∧ n (w s) = g s * d (w s) := by
  induction h with
  | source h =>
    obtain ⟨p,hp,e⟩ := src _ h
    exact ⟨p,fun _ => 1,hp,.one,by simp [e]⟩
  | one => exact ⟨_,_,.one,.one,by simp⟩
  | add _ _ h k =>
    obtain ⟨_,_,a,b,u⟩ := h
    obtain ⟨_,_,c,d,v⟩ := k
    exact ⟨_,_,(a.mul d).add (c.mul b),b.mul d,fun s => ⟨mul_pos (u s).1 (v s).1,
      by rw [(u s).2,(v s).2]; ring⟩⟩
  | sub _ _ h k =>
    obtain ⟨_,_,a,b,u⟩ := h
    obtain ⟨_,_,c,d,v⟩ := k
    exact ⟨_,_,(a.mul d).sub (c.mul b),b.mul d,fun s => ⟨mul_pos (u s).1 (v s).1,
      by rw [(u s).2,(v s).2]; ring⟩⟩
  | mul _ _ h k =>
    obtain ⟨_,_,a,b,u⟩ := h
    obtain ⟨_,_,c,d,v⟩ := k
    exact ⟨_,_,a.mul c,b.mul d,fun s => ⟨mul_pos (u s).1 (v s).1,
      by rw [(u s).2,(v s).2]; ring⟩⟩
  | div _ _ e h k =>
    obtain ⟨_,_,a,b,u⟩ := h
    obtain ⟨_,_,c,d,v⟩ := k
    refine ⟨_,_,(a.mul d).mul c,b.mul (c.mul c),fun s => ⟨mul_pos (u s).1 ?_,?_⟩⟩
    · rw [(v s).2]
      exact mul_self_pos.mpr (mul_ne_zero (e s) (v s).1.ne')
    rw [(u s).2,(v s).2]
    field_simp [e s]

lemma Rat.fraction {F : S → Plane E} {g : S → ℝ} (r : Rat (charts F) g) : Fraction F g := by
  apply r.positiveFraction F
  rintro _ ⟨i,rfl|rfl⟩
  · exact ⟨fun p => (p i).1,.source ⟨i,.inl rfl⟩,fun _ => rfl⟩
  exact ⟨fun p => (p i).2,.source ⟨i,.inr rfl⟩,fun _ => rfl⟩

lemma Fraction.test {F : Inputs N I → Plane E} {g : Inputs N I → ℝ} (r : Fraction F g)
    (h : productSeed N I E (fun s => g s.1)) :
    ∃ Q, Semi (productSeed N I E) Q ∧ ∀ x y, Q (x,F y) ↔ g x = g y := by
  obtain ⟨n,d,a,b,z⟩ := r
  have lift (f : Plane E → ℝ) (u : charts id f) : productSeed N I E (fun s => f s.2) := by
    rcases u with ⟨i,h|h⟩
    · exact .inr (.inr ⟨i,.inl (by rw [h]; rfl)⟩)
    exact .inr (.inr ⟨i,.inr (by rw [h]; rfl)⟩)
  refine ⟨_,Semi.eq ((Poly.source h).mul (b.pull Prod.snd lift)) (a.pull Prod.snd lift),?_⟩
  intro x y
  dsimp only
  rw [(z y).2,mul_left_inj' (z y).1.ne']

lemma graph [Finite N] [Finite K] [Finite E] [Finite I]
    {F : Inputs N I → Plane E} {a b c : E}
    {χ : (K → Ordering) → E → E → E → Ordering}
    (image : ∀ P, (∃ σ, Realizes a b c (χ σ) P) ↔ ∃ x, F x = P)
    (inv : ∀ i, Fraction F (fun x => x.1 i))
    (aux : ∀ i, Fraction F (fun x => x.2 i)) :
    Semi (productSeed N I E) (fun z => F z.1 = z.2) := by
  classical
  choose q u t using fun i => (inv i).test (.inl ⟨i,rfl⟩)
  choose q' u' t' using fun i => (aux i).test (.inr (.inl ⟨i,rfl⟩))
  apply ((Semi.any (fun σ => chambers (N := N) (I := I) a b c (χ σ))).both
    ((Semi.all u).both (Semi.all u'))).congr
  rintro ⟨x,p⟩
  dsimp only
  rw [image]
  constructor
  · rintro ⟨⟨y,rfl⟩,e,g⟩
    exact congrArg F (Prod.ext (funext (fun i => (t i x y).mp (e i)))
      (funext (fun i => (t' i x y).mp (g i))))
  rintro rfl
  exact ⟨⟨x,rfl⟩,fun i => (t i x x).mpr rfl,fun i => (t' i x x).mpr rfl⟩

end Mnev
