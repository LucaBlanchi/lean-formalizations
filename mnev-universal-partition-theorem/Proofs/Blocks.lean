module

public import Proofs.Circuit
public import Proofs.Program
public import Mathlib.Data.Fintype.Order
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Mnev
namespace Layout

variable {W N K : Type}

abbrev Tag (W K : Type) := Unit ⊕ W ⊕ W ⊕ K

def start : Tag W K := .inl ()
def val (i : W) : Tag W K := .inr (.inl i)
def gate (i : W) : Tag W K := .inr (.inr (.inl i))
def test (i : K) : Tag W K := .inr (.inr (.inr i))

structure Mark (W K : Type) where
  tag : Tag W K
  slot : Fin 5

variable [Fintype W] [Fintype K]

def num : Tag W K → ℕ
  | .inl _ => 0
  | .inr (.inl i) => 1 + (Fintype.equivFin W i).val
  | .inr (.inr (.inl i)) => 1 + Fintype.card W + (Fintype.equivFin W i).val
  | .inr (.inr (.inr k)) => 1 + 2 * Fintype.card W + (Fintype.equivFin K k).val

lemma num_inj : Function.Injective (num (W := W) (K := K)) := by
  have eq {A : Type} [Fintype A] {i j : A} (h : (Fintype.equivFin A i).val = (Fintype.equivFin A j).val) :
      i = j := (Fintype.equivFin A).injective (Fin.ext h)
  rintro (⟨⟩|u|u|u) (⟨⟩|v|v|v) <;> simp only [num,Sum.inr.injEq,Sum.inl.injEq] <;> intro e <;>
    first | rfl | omega | exact eq (by omega)

def code (p : Mark W K) := 5 * num p.tag + p.slot.val

lemma code_inj : Function.Injective (code (W := W) (K := K)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change 5 * num i + a.val = 5 * num j + b.val at h
  obtain rfl : i = j := num_inj (by omega)
  obtain rfl : a = b := by omega
  rfl

instance : Fintype (Mark W K) := Fintype.ofInjective
  (fun m => (m.tag,m.slot)) (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)

instance : LinearOrder (Mark W K) := LinearOrder.lift' code code_inj

instance : OrderBot (Mark W K) where
  bot := ⟨start,0⟩
  bot_le a := Nat.zero_le (code a)

instance : OrderTop (Mark W K) := Fintype.toOrderTop _

abbrev M (i : Tag W K) (s : Fin 5) : Mark W K := ⟨i,s⟩

lemma inside (i : Tag W K) {a b : Fin 5} (e : a < b) : M i a < M i b :=
  Nat.add_lt_add_left e _

lemma before {i j : Tag W K} (e : num i < num j) (a b : Fin 5) : M i a < M j b := by
  change 5*num i + a.val < 5*num j + b.val
  omega

lemma to_val (i : W) : num (start : Tag W K) < num (val i : Tag W K) := by
  change 0 < 1 + (Fintype.equivFin W i).val
  omega

lemma to_gate (i j : W) : num (val i : Tag W K) < num (gate j : Tag W K) := by
  simp only [val,gate,num]; omega

lemma to_test (i : W) (k : K) : num (val i : Tag W K) < num (test k : Tag W K) := by
  simp only [val,test,num]; omega

def probe (c : Circuit W N K) (k : K) : Probe (Mark W K) where
  l := M (val (c.neg k)) 0
  r := M (val (c.neg k)) 3
  u := M (test k) 0
  s := M (test k) 1
  w := M (test k) 2
  lr := inside _ (by decide)
  ru := (before (to_test _ _) _ _).le
  us := inside _ (by decide)
  sw := inside _ (by decide)
  isolate := by
    rintro ⟨i,b⟩ e
    change 5*num i + b.val ≤ 5*num (test k : Tag W K) + 0 ∨
      5*num (test k : Tag W K) + 2 ≤ 5*num i + b.val
    by_cases h : num i = num (test k : Tag W K)
    · obtain rfl : i = test k := num_inj h
      have hh : b ≠ 1 := fun hb => e (by rw [hb])
      omega
    omega

def row5 (a b c d : ℝ) : Fin 5 → ℝ := ![0,a,b,c,d]

def gateRow (y : W → ℝ) : Gate W → Fin 5 → ℝ
  | .input | .two | .three => row5 1 2 3 4
  | .add i j => row5 (y i) (y i+y j) (y i+y j+1) (y i+y j+2)
  | .mul i j => row5 (1/y i) 1 (y j) (y i*y j)

def cells (c : Circuit W N K) (y : W → ℝ) : Tag W K → Fin 5 → ℝ
  | .inl _ => row5 1 2 3 4
  | .inr (.inl i) => row5 (1/y i) 1 (y i) (y i+1)
  | .inr (.inr (.inl i)) => gateRow y (c.gate i)
  | .inr (.inr (.inr k)) =>
    row5 (y (c.pos k)) (y (c.pos k) + y (c.neg k))
      (y (c.pos k)+y (c.neg k)+1) (y (c.pos k)+y (c.neg k)+2)

lemma row5_mono {a b c d : ℝ} (p : 0 < a) (q : a < b) (r : b < c) (s : c < d) :
    StrictMono (row5 a b c d) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact p
  · exact q
  · exact r
  · exact s

omit [Fintype K] [Fintype W] in
lemma cells_mono {c : Circuit W N K} {y : W → ℝ} (h : c.Ok y) (t : Tag W K) :
    StrictMono (cells c y t) := by
  have standard : StrictMono (row5 1 2 3 4) := row5_mono (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have f (i) := (h i).1
  have p (i) : 0 < y i := by linarith [f i]
  have r (i) : 1/y i < 1 := (div_lt_iff₀ (p i)).mpr (by simpa using f i)
  rcases t with _|i|i|k
  · exact standard
  · exact row5_mono (one_div_pos.mpr (p i)) (r i) (f i) (by linarith)
  · rw [cells]
    cases c.gate i with
    | input | two | three => exact standard
    | add m n => exact row5_mono (p m) (by linarith [p n]) (by linarith) (by linarith)
    | mul m n => exact row5_mono (one_div_pos.mpr (p m)) (r m) (f n) (by nlinarith [p n,f m])
  · rw [cells]
    exact row5_mono (p _) (by linarith [p (c.neg k)]) (by linarith) (by linarith)

omit [Fintype K] [Fintype W] in
lemma cells_zero (c : Circuit W N K) (y : W → ℝ) (i : Tag W K) : cells c y i 0 = 0 := by
  rcases i with _|i|i|k
  · rfl
  · rfl
  · rw [cells]; cases c.gate i <;> rfl
  · rfl

def prints (c : Circuit W N K) (y : W → ℝ) (x : Mark W K → ℝ) :=
  ∀ i j, x (M i j) - x (M i 0) = cells c y i j

lemma print_exists {c : Circuit W N K} {y : W → ℝ} (h : c.Ok y) :
    ∃ x : Mark W K → ℝ, StrictMono x ∧ x ⊥ = 0 ∧ prints c y x := by
  classical
  obtain ⟨t,_,e⟩ := Finset.exists_max_image (Finset.univ : Finset (Tag W K))
    (fun i => cells c y i 4) ⟨start,Finset.mem_univ _⟩
  let L := cells c y t 4 + 1
  have p (i j) : 0 ≤ cells c y i j := by
    rw [← cells_zero c y i]; exact (cells_mono h i).monotone (Fin.zero_le _)
  have hp : 0 < L := by unfold L; linarith [p t 4]
  let x (m : Mark W K) := L * num m.tag + cells c y m.tag m.slot
  refine ⟨x,?_,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ hlt
    change 5*num i + j.val < 5*num k + l.val at hlt
    change L * num i + cells c y i j < L * num k + cells c y k l
    by_cases t' : num i = num k
    · obtain rfl := num_inj t'
      exact add_lt_add_right (cells_mono h i (by omega)) _
    have rk : (num i : ℝ) + 1 ≤ num k := by exact_mod_cast (show num i + 1 ≤ num k by omega)
    have hk : cells c y i j < L := by
      unfold L
      have ji := (cells_mono h i).monotone (show j ≤ 4 by omega)
      linarith [e i (Finset.mem_univ _)]
    nlinarith [p k l,mul_le_mul_of_nonneg_left rk hp.le]
  · change L * (↑(0 : ℕ) : ℝ) + cells c y start 0 = 0
    simp [cells_zero]
  · intro i j
    simp [x,M,cells_zero]

end Layout
end Mnev
