module

public import Proofs.Pressure

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {α ι H L : Type} [Group H] [Group L]

/-- A hold modifies the current lamp. A move refreshes one independent
marker bit at each endpoint. The shadow forgets all those labels. -/
abbrev Step (α ι : Type) := α ⊕ ι × Bit × Bit
def shadow : Step α ι → Option ι
  | .inl _ => none
  | .inr p => some p.1

def road (w : List (Step α ι)) := w.map shadow
@[simp] lemma road_nil : road ([] : List (Step α ι)) = [] := rfl
@[simp] lemma road_hold (a : α) (w : List (Step α ι)) : road (.inl a::w) = none::road w := rfl
@[simp] lemma road_move (p : ι × Bit × Bit) (w : List (Step α ι)) :
    road (.inr p::w) = some p.1::road w := rfl
@[simp] lemma road_append (u v : List (Step α ι)) : road (u++v) = road u ++ road v :=
  List.map_append

variable (b : ι → H)
def jump : Option ι → H
  | none => 1
  | some i => b i

def finish (x : H) (s : List (Option ι)) := x * val (jump b) s
@[simp] lemma finish_nil (x : H) : finish b x [] = x := mul_one x
@[simp] lemma finish_cons (x j s) : finish b x (j::s) = finish b (x*jump b j) s :=
  (mul_assoc ..).symm
@[simp] lemma finish_append (x s t) :
    finish b x (s++t) = finish b (finish b x s) t := by simp [finish,mul_assoc]
@[simp] lemma jump_none : jump b none = 1 := rfl
@[simp] lemma jump_some (i) : jump b (some i) = b i := rfl

def foot : H → List (Option ι) → Finset H
  | x, [] => {x}
  | x, j::s => insert x (foot (x*jump b j) s)

lemma start_mem (x s) : x ∈ foot b x s := by cases s <;> simp [foot]
lemma finish_mem (x s) : finish b x s ∈ foot b x s := by
  induction s generalizing x with
  | nil => simp [foot]
  | cons j s ih => rw [finish_cons,foot]; exact mem_insert_of_mem (ih _)

@[simp] lemma foot_none (x s) : foot b x (none::s) = foot b x s := by
  rw [foot,jump_none,mul_one,insert_eq_of_mem (start_mem ..)]

lemma foot_append (x s t) : foot b x (s++t) = foot b x s ∪ foot b (finish b x s) t := by
  induction s generalizing x with
  | nil => simp [foot,start_mem]
  | cons j s ih => simp only [List.cons_append,foot,ih,finish_cons,insert_union]

lemma foot_card (x s) : (foot b x s).card ≤ s.length+1 := by
  induction s generalizing x with
  | nil => simp [foot]
  | cons j s ih =>
    rw [foot,List.length_cons]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih _))

def holds (y : H) : H → List (Option ι) → ℕ
  | _, [] => 0
  | x, none::s => (if x = y then 1 else 0) + holds y x s
  | x, some i::s => holds y (x*b i) s

def localWord (y : H) : H → List (Step α ι) → List α
  | _, [] => []
  | x, .inl a::u => if x = y then a::localWord y x u else localWord y x u
  | x, .inr p::u => localWord y (x*b p.1) u

def markBit (y : H) : H → List (Step α ι) → Bit
  | _, [] => 1
  | x, .inl _::u => markBit y x u
  | x, .inr (i,c,d)::u => (if x = y then c else 1) * (if x*b i = y then d else 1) *
      markBit y (x*b i) u

variable (y x : H) (u v : List (Step α ι))

@[simp] lemma local_length : (localWord b y x u).length = holds b y x (road u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    cases a <;> simp only [localWord,road_hold,road_move,holds,ih]
    split <;> simp [ih,add_comm]

lemma local_append : localWord b y x (u++v) =
    localWord b y x u ++ localWord b y (finish b x (road u)) v := by
  induction u generalizing x with
  | nil => simp [localWord]
  | cons a u ih =>
    cases a <;> simp only [List.cons_append,localWord,road_hold,road_move,finish_cons,
      jump_none,jump_some,mul_one,ih]
    split <;> rfl

lemma bit_append : markBit b y x (u++v) =
    markBit b y x u * markBit b y (finish b x (road u)) v := by
  induction u generalizing x with
  | nil => simp [markBit]
  | cons a u ih =>
    cases a with
    | inl a => simp [markBit,ih]
    | inr p => rcases p with ⟨i,c,d⟩; simp [markBit,ih,mul_assoc]

lemma absent (e : y ∉ foot b x (road u)) :
    localWord b y x u = [] ∧ markBit b y x u = 1 := by
  induction u generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a u ih =>
    have ex : x ≠ y := by rintro rfl; exact e (start_mem ..)
    cases a with
    | inl a =>
      rw [road_hold,foot_none] at e
      simpa only [markBit,localWord,ite_eq_right ex] using ih x e
    | inr p =>
      rcases p with ⟨i,c,d⟩
      rw [road_move,foot,jump_some] at e
      have et : y ∉ foot b (x*b i) (road u) := fun h => e (mem_insert_of_mem h)
      have ez : x*b i ≠ y := by rintro rfl; exact et (start_mem ..)
      simp [localWord,markBit,ex,ez,(ih _ et).1,(ih _ et).2]

abbrev World (H L : Type) [Group H] [Group L] := (L × Bit) ≀ᵣ H
def act (g : α → L) : Step α ι → World H L
  | .inl a => ⟨fun z => (if z = 1 then g a else 1,1),1⟩
  | .inr (i,c,d) => ⟨fun z => (1,(if z = 1 then c else 1) * (if z = b i then d else 1)),b i⟩

variable (g : α → L)

lemma right_val : (val (act b g) u).right = finish b 1 (road u) := by
  have eq (a : Step α ι) : (act b g a).right = jump b (shadow a) := by cases a <;> rfl
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [val_cons,RegularWreathProduct.mul_right,eq,ih]
    simp [finish,road]

lemma left_val : (val (act b g) u).left (x⁻¹*y) =
    (val g (localWord b y x u),markBit b y x u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    change (act b g a).left (x⁻¹*y) * (val (act b g) u).left ((act b g a).right⁻¹*(x⁻¹*y)) = _
    have eq : x⁻¹*y = 1 ↔ x = y := by rw [inv_mul_eq_one,eq_comm]
    cases a with
    | inl a =>
      simp only [act,localWord,markBit,eq,inv_one,one_mul,ih]
      split <;> exact Prod.ext (by simp) (by simp)
    | inr p =>
      rcases p with ⟨i,c,d⟩
      have eq' : x⁻¹*y = b i ↔ x*b i = y := by rw [inv_mul_eq_iff_eq_mul,eq_comm]
      have h := ih (x*b i)
      rw [mul_inv_rev,mul_assoc] at h
      simp only [act,localWord,markBit,eq,eq',h]
      exact Prod.ext (by simp) rfl

theorem same_iff :
    val (act b g) u = val (act b g) v ↔ finish b 1 (road u) = finish b 1 (road v) ∧
    (∀ z, val g (localWord b z 1 u) = val g (localWord b z 1 v)) ∧
    ∀ z, markBit b z 1 u = markBit b z 1 v := by
  constructor
  · intro h
    have e (z : H) := (left_val b z 1 u g).symm.trans
      ((congrArg (fun p : World H L => p.left (1⁻¹*z)) h).trans (left_val b z 1 v g))
    exact ⟨by rw [← right_val b u g,← right_val b v g,h],
      fun z => (Prod.mk.inj (e z)).1,fun z => (Prod.mk.inj (e z)).2⟩
  rintro ⟨a,c,d⟩
  refine RegularWreathProduct.ext (funext fun z => ?_) (by rw [right_val,right_val,a])
  simpa only [inv_one,one_mul] using (left_val b z 1 u g).trans
    ((congrArg₂ Prod.mk (c z) (d z)).trans (left_val b z 1 v g).symm)

end Cheeger.Speed.Route
