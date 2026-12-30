module

public import Proofs.Geo.Blocks

/-! Divided even shuffle powers as integral families, without division in a residue ring. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G L K : Type}

variable (B : Batch (G × G)) (g : G) (ω : Fee)

def pieces (g : G) : Word G → Batch (Word G)
  | [] => Batch.point [g]
  | x::w => (Batch.point (g::x::w)).add (((pieces g w).map (List.cons x)).scale (-1))

lemma pieces_apply (w : Word G) (f : Test G) : (pieces g w).apply f = ins g f w := by
  induction w generalizing f with
  | nil => simp [pieces,ins]
  | cons x w ih =>
    rw [pieces,Batch.apply_add,Batch.apply_point,Batch.apply_scale,Batch.apply_map,ih,ins,
      neg_one_mul,sub_eq_add_neg]
    rfl

lemma pieces_degree (w : Word G) : (pieces g w).satisfies (fun z => z.length = w.length+1) := by
  induction w with
  | nil => exact fun _ => rfl
  | cons x w ih =>
    rintro (a|a)
    · rfl
    change (x::_).length = (x::w).length+1
    rw [List.length_cons,ih a,List.length_cons]

lemma pieces_fee (w : Word G) : (pieces g w).fee ω ≤ w.length+1 := by
  induction w with
  | nil => simp [pieces]
  | cons x w ih =>
    rw [pieces,Batch.fee_add,List.length_cons,Nat.cast_succ]
    have t := Batch.fee_mono ω ((pieces g w).map (List.cons x)) (-1)
    rw [Batch.fee_map] at t
    linarith [Batch.fee_point ω (g::x::w)]

def first (B : Batch (G × G)) (w : Word G) : Batch (Word G) :=
  B.bind fun y => (pieces y.2 w).map (List.cons y.1)

lemma first_apply (w : Word G) (f : Test G) : (first B w).apply f = lead B f w := by
  simp only [first,Batch.apply_bind,Batch.apply_map,pieces_apply]
  rfl

lemma first_degree (w : Word G) : (first B w).satisfies (fun z => z.length = w.length+2) := by
  refine B.sat_bind (fun y => (pieces y.2 w).map (List.cons y.1)) (P:=fun _ => True) (fun _ => trivial) ?_
  intro x _ i
  exact congrArg Nat.succ (pieces_degree x.2 w i)

lemma first_fee (w : Word G) : (first B w).fee ω ≤ B.fee ω * (w.length+1) := by
  apply B.fee_bind ω _ (P:=fun _ => True) (fun _ => trivial)
  intro x _
  rw [Batch.fee_map]
  exact pieces_fee _ _ _

def divided (B : Batch (G × G)) : ℕ → Batch (Word G)
  | 0 => Batch.point []
  | k+1 => (divided B k).bind (first B)

lemma divided_step (k : ℕ) (f : Test G) :
    (divided B (k+1)).apply f = (divided B k).apply (lead B f) := by
  rw [divided,Batch.apply_bind]
  simp only [first_apply]

lemma divided_full (k : ℕ) (f : Test G) :
    (divided B k).apply (shuffle B f) = ((k:ℤ)+1) * (divided B (k+1)).apply f := by
  induction k generalizing f with
  | zero =>
    rw [divided_step,divided,Batch.apply_point,Batch.apply_point,Nat.cast_zero,zero_add,one_mul]
    rfl
  | succ k ih =>
    rw [divided_step B k,lead_shuffle,Batch.linear,ih,divided_step B (k+1),divided_step B k,
      Nat.cast_succ]
    ring

lemma divided_degree (k : ℕ) : (divided B k).satisfies (fun w => w.length = 2*k) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    rw [divided]
    exact Batch.sat_bind _ _ ih fun w h i => (first_degree B w i).trans (by omega)

def cycleBatch (B : Batch (G × G)) (g : G) (k : ℕ) := (divided B k).bind (pieces g)

lemma cycle_apply (k : ℕ) (f : Test G) :
    (cycleBatch B g k).apply f = (divided B k).apply (ins g f) := by
  rw [cycleBatch,Batch.apply_bind]
  simp only [pieces_apply]

lemma cycle_degree (k : ℕ) :
    (cycleBatch B g k).satisfies (fun w => w.length = 2*k+1) :=
  Batch.sat_bind _ _ (divided_degree B k) fun w h i => (pieces_degree g w i).trans (by omega)

lemma cycle_closed [AddCommGroup G] {m : ℤ} (h : Boundary B g m) (k : ℕ) (f : Test G) :
    (cycleBatch B g k).apply (signed f) = 0 := by
  induction k generalizing f with
  | zero => simp [cycle_apply,divided,ins,signed,signedRest]
  | succ k ih =>
    have t : ins g (fun w => m * ins g f w) = 0 := by
      have u (v : Test G) (w : Word G) :
          ins g (fun z => m * v z) w = m * ins g v w := by
        induction w generalizing v with
        | nil => rfl
        | cons a w ih =>
          rw [ins,ins]
          change _ - ins g (fun z => m * pre a v z) w = _
          rw [ih,mul_sub]
      funext w
      rw [u,ins_square,Pi.zero_apply,mul_zero]
    apply mul_left_cancel₀ (by positivity : (k:ℤ)+1 ≠ 0)
    rw [cycle_apply,←divided_full,shuffle_ins,shuffle_signed B h,ins_add,t,add_zero,
      ←cycle_apply,ih,mul_zero]

end CyclicBar.Geo
