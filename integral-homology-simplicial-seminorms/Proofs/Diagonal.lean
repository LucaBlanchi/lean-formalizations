module

public import Proofs.Faces
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

abbrev I := Fin 3
abbrev Q (B : Type) := I → Bool → B
abbrev C (B : Type) (n : ℕ) := (Fin n → B) → ℝ

variable {B X : Type} {n : ℕ}

def face (t : Fin (n+1) → X) (k : Fin (n+1)) : Fin n → X := t ∘ k.succAbove

def prepend (x : X) (t : Fin n → X) : Fin (n+1) → X := Fin.cons x t

@[simp] theorem prep_zero (x : X) (t : Fin n → X) : prepend x t 0 = x := rfl
@[simp] theorem prep_succ (x : X) (t : Fin n → X) (i : Fin n) : prepend x t i.succ = t i := by
  simp [prepend]

def sign {m : ℕ} (i : Fin m) : ℝ := (-1:ℝ)^i.val

theorem abs_sign {m : ℕ} (i : Fin m) : |sign i| = 1 := by simp [sign]

def d (f : C X n) : C X (n+1) := fun t => ∑ i, sign i * f (face t i)

/-- The two consequences of alternation used in the correction. -/
def alternating (f : C X (n+1)) :=
  (∀ t, f t ≠ 0 → Function.Injective t) ∧
  ∀ t i, f t = sign i * f (prepend (t i) (face t i))

def pr (i : I) (b : Bool) (x : Q B) := x i b

def raw (i : I) (f : C B n) (t : Fin n → Q B) : ℝ :=
  f (pr i false ∘ t) - f (pr i true ∘ t)

variable [Group B]

/-- Equality of these data says that two tuples are in the same left
coset of the i-th diagonal. -/
def phase (i : I) (x : Q B) := x i false * (x i true)⁻¹

def same (i : I) (x y : Q B) :=
  phase i x = phase i y ∧ ∀ j, j ≠ i → x j = y j

def inside (i : I) (t : Fin n → Q B) := ∀ j k, same i (t j) (t k)

def aligned (i : I) (o : Q B) (t : Fin (n+1) → Q B) :=
  prepend (o i false) (prepend (phase i (t 0) * o i true) (pr i false ∘ t))

def segment (i : I) (f : C B (n+3)) (t : Fin (n+2) → Q B) (k : Fin (n+2)) :=
  if inside i (face t k) then f (aligned i (t k) (face t k)) else 0

def beta (i : I) (f : C B (n+3)) : C (Q B) (n+2) :=
  fun t => -∑ k, sign k * segment i f t k

def corrected (f : C B (n+3)) : C (Q B) (n+3) :=
  fun t => ((∑ i, raw i f t) - ∑ i, d (beta i f) t) / 6

theorem same.refl {i : I} (x : Q B) : same i x x := ⟨rfl,fun _ _ => rfl⟩

theorem same.symm {i : I} {x y : Q B} (h : same i x y) : same i y x :=
  ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩

theorem same.trans {i : I} {x y z : Q B} (h : same i x y) (k : same i y z) : same i x z :=
  ⟨h.1.trans k.1,fun j hj => (h.2 j hj).trans (k.2 j hj)⟩

theorem inside.face {i : I} {t : Fin (n+1) → Q B} (h : inside i t) (k) :
    inside i (Diagonal.face t k) := fun _ _ => h _ _

theorem face_same {i : I} {t : Fin (n+1) → Q B} {k} (h : inside i (face t k))
    {a b} (ha : a ≠ k) (hb : b ≠ k) : same i (t a) (t b) := by
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hb
  exact h a b

theorem segment_ne {i : I} {f : C B (n+3)} {t : Fin (n+2) → Q B} {k}
    (hn : segment i f t k ≠ 0) : inside i (face t k) ∧ f (aligned i (t k) (face t k)) ≠ 0 := by
  unfold segment at hn
  split at hn
  · exact ⟨by assumption,hn⟩
  · contradiction

theorem phase_mul (i : I) (x : Q B) : phase i x * x i true = x i false := by simp [phase]

theorem outsider {i : I} {f : C B (n+3)} {t : Fin (n+2) → Q B} {k}
    (ha : alternating f) (hn : segment i f t k ≠ 0) {a} (h : a ≠ k) :
    phase i (t a) ≠ phase i (t k) := by
  obtain ⟨h₁,h₂⟩ := segment_ne hn
  intro he
  have hp := (face_same h₁ (Fin.succAbove_ne k 0) h).1.trans he
  have heq : aligned i (t k) (face t k) 0 = aligned i (t k) (face t k) (Fin.succ 0) := by
    simp only [aligned,prep_zero,prep_succ,face,Function.comp_apply,hp,phase_mul]
  exact (Fin.succ_ne_zero _) (ha.1 _ h₂ heq).symm

theorem other_equal {i j : I} {f : C B (n+3)} {t : Fin (n+2) → Q B} {k}
    (ha : alternating f) (hn : segment i f t k ≠ 0) {a b} (hab : a ≠ b)
    (h : same j (t a) (t b)) : i = j := by
  by_contra hij
  have he := h.2 i hij
  by_cases ak : a = k
  · subst a
    exact outsider ha hn (Ne.symm hab) (by simp [phase,he])
  by_cases bk : b = k
  · subst b
    exact outsider ha hn hab (by simp [phase,he])
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ak
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq bk
  have heq : aligned i (t k) (face t k) a.succ.succ = aligned i (t k) (face t k) b.succ.succ := by
    simp [aligned,face,pr,he]
  have hh := ha.1 _ (segment_ne hn).2 heq
  exact hab (congrArg _ (Fin.succ_injective _ (Fin.succ_injective _ hh)))

end
end ZeroSeminorm.Diagonal
