module

public import Proofs.Single.Extract

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

abbrev Tags (T Q I : Type) := T ⊕ Q ⊕ I × Q
abbrev C (T Q I : Type) := Expr Unit (Tags T Q I)

def mark (ρ : T → D) (keep : I → Prop) : Tags T Q I → D × Q
  | .inl t => (ρ t,1)
  | .inr (.inl q) => (1,q)
  | .inr (.inr (i,q)) => (1,if keep i then 1 else q)

def run (ρ : T → D) (keep : I → Prop) (f : D × Q → K) (e : C T Q I) (d : D) : Q → K :=
  fun q => Expr.eval (Expr.trans K (mark ρ keep)) (fun _ => f) e (d,q)

def atom : C T Q I := .atom ()
def add (e g : C T Q I) : C T Q I := .sub e (.sub .zero g)
def times : ℕ → C T Q I → C T Q I
  | 0,_ => .zero
  | n+1,e => add (times n e) e
def many {Y : Type} [Fintype Y] (e : Y → C T Q I) : C T Q I :=
  (univ.toList.map e).foldr add .zero

def spin (q : Q) (e : C T Q I) : C T Q I := .shift (.inr (.inl q)) e

variable (ρ : T → D) (keep : I → Prop) (f : D × Q → K) (d : D)
omit [Fintype Q] in
theorem run_add (e g : C T Q I) :
    run ρ keep f (add e g) d = run ρ keep f e d + run ρ keep f g d := by
  ext; simp [add,run,Expr.eval]

omit [Fintype Q] in
theorem run_sub (e g : C T Q I) :
    run ρ keep f (.sub e g) d = run ρ keep f e d - run ρ keep f g d := rfl

omit [Fintype Q] in
theorem run_times (e : C T Q I) (n : ℕ) :
    run ρ keep f (times n e) d = (n:K) • run ρ keep f e d := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_smul]; rfl
  | succ n ih => rw [times,run_add,ih,Nat.cast_succ,add_smul,one_smul]

omit [Fintype Q] in
theorem run_many {Y : Type} [Fintype Y] (e : Y → C T Q I) :
    run ρ keep f (many e) d = ∑ y, run ρ keep f (e y) d := by
  have he (l : List Y) : run ρ keep f ((l.map e).foldr add .zero) d =
      (l.map (fun y => run ρ keep f (e y) d)).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons,List.foldr_cons,List.sum_cons,run_add,ih]
  rw [many,he,Finset.sum_map_toList]

omit [Fintype Q] in
theorem run_spin (q : Q) (e : C T Q I) :
    run ρ keep f (spin q e) d = rot K q (run ρ keep f e d) := by
  ext; simp [run,spin,Expr.eval,Expr.trans,mark]

def total (H : Subgroup Q) (e : C T Q I) :=
  times H.index (many fun q : H => spin q.val e)

theorem run_total [NeZero (Nat.card Q : K)] (H : Subgroup Q) (e : C T Q I) :
    run ρ keep f (total H e) d = (Nat.card Q : K) • mean K H (run ρ keep f e d) := by
  rw [total,run_times,run_many]
  simp_rw [run_spin]
  ext q
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,rot_apply,mean,LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [← H.index_mul_card,Nat.cast_mul,mul_assoc,mul_inv_cancel_left₀ (card_not_zero H)]

end PadicBetti.Single
