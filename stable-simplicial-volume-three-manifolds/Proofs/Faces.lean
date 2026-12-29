module

public import Proofs.Bound

@[expose] public section
open Matrix
namespace JSJLocal.Minors

variable {F I : Type*} [Fintype F] [DecidableEq F] {n P J : ℕ}

def dot (i : Option F) (j : F) : ℤ := if i = some j then 1 else 0

/-- Boundary matrix, with one ROW per simplex. Pair up the positive and
negative faces in any order, leaving the last negative slot empty if needed.
All slots can contain repeated faces, including pairs with equal endpoints. -/
def Boundary (P J : ℕ) (B : Matrix I F ℤ) :=
  ∃ (a : I → Fin P → F) (b : I → Fin P → Option F),
    (∀ i j, J ≠ 0 → ((b i j).isSome ↔ j.val < J)) ∧
    ∀ i f, B i f = ∑ j, (dot (some (a i j)) f - dot (b i j) f)

/-- A coloring groups face coordinates. A discarded face has color none. -/
def paint (c : F → Option (Fin n)) : Matrix F (Fin n) ℤ :=
  Matrix.of (fun f => dot (c f))

def Good (J : ℕ) (c : F → Option (Fin n)) := J = 0 ∨ ∀ f, (c f).isSome

def minor (B : Matrix I F ℤ) (s : Fin n → I) (c : F → Option (Fin n)) :=
  (B * paint c).submatrix s id

omit [Fintype F] [DecidableEq F] in
theorem dot_atom (u v : Option (Fin n)) : Atom (fun i => dot u i - dot v i) := by
  constructor
  · intro j
    simp only [dot,abs_le]
    split <;> split <;> omega
  constructor <;> intro i j <;> simp only [dot] <;> split_ifs <;> grind

omit [Fintype F] [DecidableEq F] in
theorem dot_total {u : Option (Fin n)} (h : u.isSome) : ∑ j, dot u j = 1 := by
  cases u with
  | none => contradiction
  | some i => simp [dot]

theorem dot_paint (c : F → Option (Fin n)) (u : Option F) (i : Fin n) :
    ∑ f, dot u f * paint c f i = dot (u.bind c) i := by
  cases u with
  | none => simp [dot]
  | some f =>
    rw [Finset.sum_eq_single f]
    · simp [paint,dot]
    · intro g _ h; simp [dot,Ne.symm h]
    · simp

theorem compressed_bound (hn : 0 < n) (l : J ≤ P)
    (B : Matrix I F ℤ) (h : Boundary P J B)
    (s : Fin n → I) (c : F → Option (Fin n)) (g : Good J c) :
    |(minor B s c).det| ≤ (P : ℤ)^n - (J : ℤ)^n := by
  obtain ⟨a,b,hb,e⟩ := h
  let v : Fin n → Fin P → Fin n → ℤ := fun i j k =>
    dot (c (a (s i) j)) k - dot ((b (s i) j).bind c) k
  have eq : minor B s c = Matrix.of (fun i => ∑ j, v i j) := by
    ext i k
    simp only [minor, submatrix_apply, id_eq, mul_apply,e,Finset.sum_mul,sub_mul,of_apply,
      Finset.sum_apply,v]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib,dot_paint,dot_paint]; rfl
  rw [eq]
  apply sum_bound hn l v (fun _ _ => dot_atom _ _)
  intro i j hj
  rcases g with h|h
  · omega
  have u := (hb (s i) j (by omega)).mpr hj
  have t : ((b (s i) j).bind c).isSome := by
    cases e : b (s i) j with
    | none => rw [e] at u; contradiction
    | some f => exact h _
  simp only [v,Finset.sum_sub_distrib,dot_total t,dot_total (h _),sub_self]

end JSJLocal.Minors
