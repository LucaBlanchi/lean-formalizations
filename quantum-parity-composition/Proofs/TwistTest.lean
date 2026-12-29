module
public import Proofs.ProbeWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tensoring the witness with parity preserves the obstruction at the shifted level. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


namespace Probe

def diagonal (i : Option (A ⊕ B)) (y : Cube B) : Op (Cube A) :=
  match i with
  | none => LinearMap.id
  | some (.inl j) => reflect j
  | some (.inr j) => sign (y j) • LinearMap.id

def extended (i : Option (A ⊕ B)) : Op (Cube B × Cube A) :=
  lanes (diagonal i)

theorem extended_le : contractive (extended (A:=A) (B:=B)) := by
  intro i w
  rw [lane_inner,lane_inner w w]
  refine sum_le_sum fun y _ => ?_
  change inner (diagonal i y (lane w y)) (diagonal i y (lane w y)) ≤ _
  cases i with
  | none => exact le_rfl
  | some j => cases j with
    | inl j => exact (isometry (.some j) _).le
    | inr j => simp [diagonal,← mul_assoc]

omit [Fintype B] in
theorem factor_word (l : List (Option (A ⊕ B))) :
    ∃ (a : List (Option A)) (b : List (Option B)), a.length+b.length=l.length ∧
      (∀ x y, word l (combine x y) = word a x * word b y) ∧
      ∀ v w, runWord extended l (tensor v w) = tensor (word b*v) (runWord (basic A) a w) := by
  induction l with
  | nil => exact ⟨[],[],rfl,fun _ _ => (one_mul _).symm,fun _ _ => by ext; simp [runWord,word,tensor]⟩
  | cons i l ih =>
    obtain ⟨a,b,h,g,z⟩ := ih
    have d (v w) : runWord extended (i::l) (tensor v w) =
        extended i (tensor (word b*v) (runWord (basic A) a w)) :=
      congrArg (extended i) (z v w)
    have u (x y) : word (i::l) (combine x y) =
        letter (combine x y) i * (word a x * word b y) :=
      congrArg (letter (combine x y) i * ·) (g x y)
    cases i with
    | none =>
      refine ⟨none::a,b,by simp;omega,fun x y => ?_,fun v w => ?_⟩
      · rw [u];simp [word,letter]
      rw [d];rfl
    | some j => cases j with
      | inl i =>
        refine ⟨some i::a,b,by simp;omega,fun x y => ?_,fun v w => ?_⟩
        · rw [u];simp [word,letter,combine,mul_assoc]
        rw [d]
        ext ⟨y,x⟩
        change reflect i (((word b*v) y) • runWord (basic A) a w) x =
          (word b*v) y * reflect i (runWord (basic A) a w) x
        rw [map_smul];rfl
      | inr i =>
        refine ⟨a,some i::b,by simp;omega,fun x y => ?_,fun v w => ?_⟩
        · rw [u];simp [word,letter,combine];ring
        rw [d]
        ext ⟨y,x⟩
        change sign (y i) * ((word b*v) y * runWord (basic A) a w x) =
          ((word (some i::b)*v) y) * runWord (basic A) a w x
        simp [word,letter,mul_assoc]

def lifted (A B : Type) [Fintype A] [Fintype B] (x : Cube (A ⊕ B)) :=
  charge A (x ∘ Sum.inl) * chi B (x ∘ Sum.inr)

local instance (A B : Type) : DecidableEq (A ⊕ B) := Classical.typeDecidableEq _
theorem lifted_eval (p : Vec (Cube (A ⊕ B))) (a : Vec (Cube A)) (b : Vec (Cube B))
    (h : ∀ x y, p (combine x y) = a x * b y) :
    inner (lifted A B) p = inner (chi B) b * inner (charge A) a := by
  let e : Cube B × Cube A ≃ Cube (A ⊕ B) :=
    ⟨fun z => combine z.2 z.1,fun x => (x ∘ Sum.inr,x ∘ Sum.inl),fun _ => rfl,by
      intro x;ext i;cases i<;>rfl⟩
  rw [inner,← e.sum_comp,Fintype.sum_prod_type,inner,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [inner,mul_sum]
  apply sum_congr rfl
  intro x _
  change (charge A x * chi B y) * p (combine x y) = _
  rw [h];ring

theorem extended_moment (ha : 2 ≤ Fintype.card A) (l : List (Option (A ⊕ B)))
    (h : l.length ≤ 2*Fintype.card A-2+Fintype.card B) :
    inner (tensor (chi B) (encode 1)) (runWord extended l (tensor 1 (encode 1))) =
      inner (lifted A B) (word l) := by
  obtain ⟨a,b,e,f,g⟩ := factor_word l
  rw [g,mul_one,tensor_inner,lifted_eval _ _ _ f]
  by_cases z : b.length < Fintype.card B
  · have t : inner (chi B) (word b) = 0 := parity_orthogonal (word_low b) z
    rw [t,zero_mul,zero_mul]
  rw [signed_moments ha _ (by omega)]

theorem obstruction (ha : 2 ≤ Fintype.card A) (B : Type) [Fintype B]
    (ht : t ≤ 2*Fintype.card A-2+Fintype.card B) :
    ¬ fcbLE (fun x => sign (xorFn (conjunction A) (parity B) x)) t 1 := by
  intro h
  have e : inner (chi B) (chi B) = count B := by simp [inner,chi,count]
  have z : inner (1:Vec (Cube B)) 1 = count B := by simp [inner,count]
  have p : 0 < count B := by unfold count; positivity
  obtain ⟨j,r⟩ := charge_gap ha
  have q := h _ _ (tensor (chi B) (encode 1)) (tensor 1 (encode 1)) extended (lifted A B)
    extended_le (by rw [tensor_inner,tensor_inner,e,z])
    (by rw [tensor_inner,z]; exact mul_pos p j)
    (fun l hl => extended_moment ha _ (hl.trans_le ht))
  erw [one_mul,tensor_inner,z,lifted_eval (fun x => sign (xorFn (conjunction A) (parity B) x)) (fun x => sign (conjunction A x)) (chi B)
    (fun x y => sign_xor _ _),e] at q
  exact (mul_lt_mul_of_pos_left r p).not_ge ((le_abs_self _).trans q)

end Probe
end ParityComposition
