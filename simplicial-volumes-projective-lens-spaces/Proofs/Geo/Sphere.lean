module

public import Proofs.Geo.Stage
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Basic

/-! Euclidean spheres with paired real coordinates, and a filtration by open sets. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

open Complex
variable {N j k : ℕ} {u : ℂ}

abbrev Pt := ℕ → ℂ

def Fits (N : ℕ) (x : Pt) :=
  (∀ j, N ≤ 2*j → x j = 0) ∧ (∀ j, N ≤ 2*j+1 → (x j).im = 0)

def square (N : ℕ) (x : Pt) := ∑ j ∈ range N, ‖x j‖^2

abbrev Sphere (N : ℕ) := {x : Pt // Fits N x ∧ square N x = 1}

lemma Fits.smul {x : Pt} (h : Fits N x) (t : ℝ) : Fits N (t • x) := by
  constructor
  · intro j p; simp [h.1 _ p]
  intro j p; simp [h.2 _ p]

lemma Fits.add {x y : Pt} (h : Fits N x) (g : Fits N y) : Fits N (x+y) :=
  ⟨fun i p => by simp [h.1 _ p,g.1 _ p],fun i p => by simp [h.2 _ p,g.2 _ p]⟩

lemma square_smul (t : ℝ) (x : Pt) : square N (t • x) = t^2 * square N x := by
  simp [square,mul_pow,← mul_sum]

lemma square_pos {x : Pt} (h : Fits N x) (p : x ≠ 0) : 0 < square N x := by
  obtain ⟨i,v⟩ := Function.ne_iff.mp p
  apply sum_pos'
  · intro _ _;exact sq_nonneg _
  have l : 2*i < N := lt_of_not_ge fun q => v (h.1 _ q)
  exact ⟨i,mem_range.mpr (by omega),sq_pos_of_pos (norm_pos_iff.mpr v)⟩

lemma exists_coord (x : Sphere N) : ∃ i, 2*i < N ∧ x.val i ≠ 0 := by
  by_contra! h
  have e : x.val = 0 := by
    funext j
    rcases lt_or_ge (2*j) N with q|q
    · exact h j q
    exact x.property.1.1 _ q
  have z := x.property.2
  simp [e,square] at z

def unit (N : ℕ) (x : Pt) : Pt := (Real.sqrt (square N x))⁻¹ • x

lemma unit_mem {x : Pt} (h : Fits N x) (p : x ≠ 0) :
    Fits N (unit N x) ∧ square N (unit N x) = 1 := by
  have t := square_pos h p
  refine ⟨h.smul _,?_⟩
  rw [unit,square_smul,inv_pow,Real.sq_sqrt t.le,inv_mul_cancel₀ t.ne']

lemma unit_val (x : Sphere N) : unit N x.val = x.val := by simp [unit,x.property.2]

lemma unit_cont (N : ℕ) : ContinuousOn (unit N) {x | Fits N x ∧ x ≠ 0} := by
  have h : Continuous (square N) := by unfold square;fun_prop
  exact ((h.sqrt.continuousOn).inv₀ (fun _ q =>
    (Real.sqrt_pos.mpr (square_pos q.1 q.2)).ne')).smul continuousOn_id

lemma polar (hj : 2*j < N) (hu : ‖u‖ = 1) (hi : 2*j+1 < N ∨ u.im = 0) :
    Fits N (Pi.single j u) ∧ square N (Pi.single j u) = 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i p;rw [Pi.single_eq_of_ne (by omega)]
  · intro i p
    by_cases q : i=j
    · subst i;rw [Pi.single_eq_same];exact hi.resolve_left (by omega)
    simp [q]
  simp [square,Pi.single_apply,apply_ite,ite_pow,hu,show j < N by omega]

def pole (hj : 2*j < N) (hu : ‖u‖ = 1) (hi : 2*j+1 < N ∨ u.im = 0) : Sphere N :=
  ⟨_,polar hj hu hi⟩

def Live (N j : ℕ) : Set (Sphere N) := {x | ∃ i < j, x.val i ≠ 0}
def Half (N j : ℕ) : Set (Sphere N) := Live N j ∪ {x | (x.val j).re ≠ 0}
def First (N j : ℕ) : Set (Sphere N) := {x | ∀ i ≥ j, x.val i = 0}

theorem first_live : First N j ⊆ Live N j := by
  intro x hx
  obtain ⟨i,_,v⟩ := exists_coord x
  exact ⟨i,lt_of_not_ge (fun q => v (hx i q)),v⟩

theorem live_zero (N : ℕ) : Live N 0 = ∅ := by ext; simp [Live]

theorem live_all (h : N = 2*j) : Live N j = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,p,q⟩ := exists_coord x
  exact ⟨i,by omega,q⟩

theorem half_all (h : N = 2*j+1) : Half N j = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,p,q⟩ := exists_coord x
  by_cases e : i=j
  · subst i
    exact Or.inr fun r => q (Complex.ext r (x.property.1.2 _ h.le))
  exact Or.inl ⟨i,by omega,q⟩

lemma live_open (N j : ℕ) : IsOpen (Live N j) := by
  rw [show Live N j = ⋃ i < j, {x : Sphere N | x.val i ≠ 0} by ext;simp [Live]]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma half_open (N j : ℕ) : IsOpen (Half N j) :=
  (live_open N j).union (isOpen_ne_fun (Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val)) continuous_const)

end CyclicBar.Geo
