module
public import Proofs.Lines
public import Proofs.SquareSystem

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset Substitution

/-- PC uses only positive literals. PCR also has a separate negative literal. -/
abbrev Sign (pcr : Bool) := { b : Bool // b = false ∨ pcr = true }
abbrev Slot (m : ℕ) := Fin m × Fin m × Unit
abbrev Var (m : ℕ) (pcr : Bool) := Slot m × Bool × Sign pcr
abbrev Sample := Bool × Bool

variable {m k : ℕ} {pcr : Bool} {K : Type} [Field K]
def posLit (pcr : Bool) (z : Slot m) (b : Bool) : Var m pcr := (z,b,⟨false,.inl rfl⟩)

def pairSum (K : Type) [Field K] (pcr : Bool) (i : Fin m) : MvPolynomial (Var m pcr) K :=
  ∑ j : Fin m, ∑ b : Bool, X (posLit pcr (i,j,()) b)

def inputs (K : Type) [Field K] (m : ℕ) (pcr : Bool) : Set (MvPolynomial (Var m pcr) K) :=
  {P | (∃ i, P = X i ^ 2 - X i) ∨
    (∃ i : Var m pcr, i.2.2.val = true ∧ P = X (posLit pcr i.1 i.2.1) + X i - 1) ∨
    (∃ i, P = pairSum K pcr i ^ 2) ∨ P = (∑ i : Fin m, pairSum K pcr i) - 1}

/-- One bit selects the free member of the pair. The other sets its partner in PCR. -/
def fixedBit (pcr : Bool) (s : Sample) := pcr && s.2

def allowed (i : Var m pcr) : Finset Sample :=
  univ.filter fun s => i.2.1 = s.1 ∨ i.2.2.val ≠ fixedBit pcr s

theorem allowed_card (i : Var m pcr) : (allowed i).card ≤ if pcr then 3 else 2 := by
  obtain ⟨z,b,⟨c,h⟩⟩ := i
  cases pcr <;> cases b <;> cases c <;> try simp at h
  all_goals simp only [allowed]; decide

def bit (K : Type) [Field K] (pcr : Bool) (s : Sample) : K :=
  if fixedBit pcr s then 1 else 0

def raw (K : Type) [Field K] (pcr : Bool) (w : Slot m → Sample) (z : Slot m) (b : Bool) :
    MvPolynomial (Slot m) K :=
  if b = (w z).1 then X z else C (bit K pcr (w z))

def imageLit (K : Type) [Field K] (w : Slot m → Sample) (i : Var m pcr) :
    MvPolynomial (Slot m) K :=
  let v := raw K pcr w i.1 i.2.1
  if i.2.2.val then 1 - v else v

theorem kill (w : Slot m → Sample) (i : Var m pcr) (h : w i.1 ∉ allowed i) :
    imageLit K w i = 0 := by
  simp [allowed] at h
  simp only [imageLit,raw,ite_eq_right h.1,bit,h.2]
  cases fixedBit pcr (w i.1) <;> simp

theorem literal_cases (K : Type) [Field K] (w : Slot m → Sample) (i : Var m pcr) :
    imageLit K w i = 0 ∨ imageLit K w i = 1 ∨ imageLit K w i = X i.1 ∨
    imageLit K w i = 1 - X i.1 := by
  unfold imageLit raw bit
  split_ifs <;> simp

theorem ml_idem (P : MvPolynomial (Slot m) K) : ml (ml P) = ml P := by
  rw [P.as_sum,map_sum,map_sum]
  simp only [ml_mono,flat_support]

theorem literal_vars (w : Slot m → Sample) (i : Var m pcr) :
    (imageLit K w i).vars ⊆ {i.1} := by
  rcases literal_cases K w i with h|h|h|h <;> rw [h]
  · simp
  · simp
  · simp
  · rw [sub_eq_add_neg,← neg_one_mul,← map_one (C (σ := Slot m) (R := K)),← map_neg]
    apply (vars_add_subset ..).trans
    simp only [vars_C,empty_union]
    apply (vars_mul ..).trans
    simp

theorem literal_ml (w : Slot m → Sample) (i : Var m pcr) :
    (imageLit K w i).totalDegree ≤ 1 ∧ ∀ P : MvPolynomial (Slot m) K,
      ml (ml P * imageLit K w i) = ml (P * imageLit K w i) := by
  rcases literal_cases K w i with h|h|h|h <;> rw [h]
  · simp
  · simp [ml_idem]
  · simp [ml_mul_X]
  · refine ⟨(totalDegree_sub ..).trans (by simp),?_⟩
    intro P
    rw [mul_sub,mul_one,map_sub,ml_idem,ml_mul_X,mul_sub,mul_one,map_sub]

end RadicalPC.Size
