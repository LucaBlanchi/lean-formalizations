module

public import Proofs.Inverse
public import Proofs.Tower
public import Proofs.Offsets

@[expose] public noncomputable section

namespace Mnev
open Side Geometry
variable {N K E S : Type}

def charts (p : S → E → ℝ × ℝ) : Seed S :=
  fun g => ∃ i, g = (fun s => (p s i).1) ∨ g = (fun s => (p s i).2)

/-- A common sequence of open-interval projections and a global rational
change of coordinates in both directions. Points of S record realizations. -/
def Stable (f : K → MvPolynomial N ℤ) (a b c u : E) (r : N → Fin 4 → E)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (S : Type) (p : S → E → ℝ × ℝ) (base : S → N → ℝ) (B : Seed S),
    Function.Surjective base ∧
    (∀ σ P, Realizes a b c (χ σ) P ↔ ∃ s, p s = P ∧ ∀ k, sgn (value (f k) (base s)) = σ k) ∧
    (∀ s, decode u r (p s) = base s) ∧
    Adds (family base) B ∧
    (∀ g, charts p g → Rat B g) ∧ (∀ g, B g → Rat (charts p) g)

namespace Layout
variable {W : Type} [Fintype W] [Fintype K] {c : Circuit W N K}

def pieces (m : Model c) := m.property.blocks
abbrev System (c : Circuit W N K) :=
  State (fun m : Model c => m.val ⊤) pieces

def affine (s : System c) (i : Space c) := (s.base.property.image s.param i).pt
def allVars (c : Circuit W N K) : Seed (System c) := State.full (ledger c)

lemma piece_rat {f : K → MvPolynomial N ℤ} (C : Compiler c f) (j : Rules c ⊕ K) (t : Side) :
    Rat (ledger c) (fun m => (pieces m j).X t) ∧ Rat (ledger c) (fun m => (pieces m j).Z t) := by
  have x : Rat (ledger c) (fun m => (pieces m j).x) := by cases j <;> exact known C _
  have u : Rat (ledger c) (fun m => (pieces m j).u) := by cases j <;> exact known C _
  have g : Rat (ledger c) (fun m => (pieces m j).g) := by
    cases j <;> exact (known C _).sub (known C _)
  have h : Rat (ledger c) (fun m => (pieces m j).h) := by
    cases j <;> exact (known C _).sub (known C _)
  have gp (m : Model c) := (pieces m j).gpos.ne'
  have hp (m : Model c) := (pieces m j).hpos.ne'
  cases t
  · exact ⟨Rat.zero,Rat.zero⟩
  · exact ⟨Rat.zero,Rat.one.neg⟩
  · exact ⟨Rat.one.div g gp,x.div g gp⟩
  exact ⟨Rat.one.div h hp,u.div h hp⟩

lemma all_steps [Fintype N] {f : K → MvPolynomial N ℤ} (C : Compiler c f) :
    Adds (family (fun s : System c => source c s.base)) (allVars c) := by
  have iso : family (fun s : System c => source c s.base) =
      pull (fun s : System c => s.base) (family (source c)) := by
    ext g
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩
    rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  rw [iso]
  exact ((base_adds C).pullback _ (State.onto (fun m => m.property.pos _))).trans
    (State.tower (fun m => m.property.pos _) (known C ⊤) (fun i j => (piece_rat C i j).1)
      (fun i j => (piece_rat C i j).2))

lemma shade (s : System c) : Shadow level s.base.val
    (liftW s.base.property.blocks s.param) (s.base.val ⊤) :=
  make_shadow s.base.property.mono s.base.property.pos
    (fun _ => s.base.property.mono.monotone le_top) (s.base.property.pos ⊤) s.ok

lemma forward {f : K → MvPolynomial N ℤ} (C : Compiler c f) :
    ∀ g, charts (affine (c := c)) g → Rat (allVars c) g := by
  have liftRat {f : Model c → ℝ} (h : Rat (ledger c) f) :
      Rat (allVars c) (fun s => f s.base) :=
    (h.pullback State.base).mono (fun _ z => .inl z)
  have raw_rat (i : Space c) :
      Rat (allVars c) (fun s => (s.base.property.image s.param i).x) ∧
      Rat (allVars c) (fun s => (s.base.property.image s.param i).y) ∧
      Rat (allVars c) (fun s => (s.base.property.image s.param i).z) := by
    rcases i with (_|b)|(_|⟨j,t⟩)
    · exact ⟨Rat.zero,Rat.zero,Rat.one⟩
    · exact ⟨Rat.one,Rat.zero,liftRat (known C b)⟩
    · exact ⟨Rat.zero,Rat.one,Rat.zero⟩
    have tick (u : Bool) : Rat (allVars c) (State.tick (j,u)) := .source (.inr ⟨(j,u),rfl⟩)
    have h := State.rat_point (a := fun s : System c => s.param j) (q' := fun s : System c =>
      pieces s.base j) (tick false) (tick true) t (liftRat (piece_rat C j t).1)
        (liftRat (piece_rat C j t).2)
    exact ⟨h.1,Rat.one,h.2⟩
  rintro _ ⟨i,hi⟩
  obtain ⟨x,y,z⟩ := raw_rat i
  have w := (x.add y).add z
  have e (s : System c) : (s.base.property.image s.param i).w ≠ 0 := ((shade s).weight i).ne'
  rcases hi with rfl|rfl
  · exact y.div w e
  exact z.div w e

lemma backward : ∀ g, allVars c g → Rat (charts affine) g := by
  let seed := charts (affine (c := c))
  have x (i : Space c) : Rat seed (fun s => (affine s i).1) := .source ⟨i,.inl rfl⟩
  have y (i : Space c) : Rat seed (fun s => (affine s i).2) := .source ⟨i,.inr rfl⟩
  have coord (b : Mark W K) : Rat seed (fun s => s.base.val b) := by
    have nn (s : System c) : 1 - (affine s (bar b)).1 - (affine s (bar b)).2 ≠ 0 := by
      change (lift (P (s.base.val b)).pt).x ≠ 0
      have hw : 0 < (P (s.base.val b)).w := (shade s).weight (bar b)
      rw [pt_lift _ hw]
      change (P (s.base.val b)).w⁻¹ * 1 ≠ 0
      positivity
    exact ((y (bar b)).div ((Rat.one.sub (x (bar b))).sub (y (bar b))) nn).congr
      (fun s => coord_pt _ (s.base.property.pos _))
  have ordinate (j : Rules c ⊕ K) (t : Side) :
      Rat seed (fun s => ((pieces s.base j).point (s.param j) t).z) := by
    let i : Space c := aux j t
    let p (s : System c) := (pieces s.base j).point (s.param j) t
    have hw (s : System c) : (p s).w ≠ 0 := ((shade s).weight i).ne'
    have nz (s : System c) : (affine s i).1 ≠ 0 := div_ne_zero one_ne_zero (hw s)
    apply ((y i).div (x i) nz).congr
    intro s
    change ((p s).z / (p s).w) / (1 / (p s).w) = (p s).z
    field_simp [hw s]
  rintro g (⟨f,h,rfl⟩|⟨⟨j,u⟩,rfl⟩)
  · exact ledger_rat (m := State.base) coord _ h
  have a : Rat seed (fun s => (s.param j).a) := by
    simpa [Quad.point,Quad.atPoint,dot,Quad.Z] using ordinate j A
  cases u
  · have b : Rat seed (fun s => (s.param j).a - (s.param j).d) := by
      simpa [Quad.point,Quad.atPoint,dot,Quad.Z,sub_eq_add_neg] using ordinate j B
    have d : Rat seed (fun s => (s.param j).d) := by simpa using a.sub b
    exact d.div a (fun s => (s.param j).pos.ne')
  exact a

end Layout
end Mnev
