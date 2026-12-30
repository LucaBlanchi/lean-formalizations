module

public import Proofs.Single.Circuit

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

variable (P : Panel Q X I) (ρ : T → D) (keep : I → Prop) (f : D × Q → K)

def split (a : Slice Q) (e : C T Q I) : C T Q I :=
  .sub (total a.fine e) (total a.coarse e)

def read (x : X) : C T Q I := split P.top (spin (P.place x)⁻¹ atom)
def out : Option I → C T Q I
  | none => total ⊤ atom
  | some i => split (P.side i) atom

def wire : Expr X T → C T Q I
  | .atom x => read P x
  | .zero => .zero
  | .sub a b => .sub (wire a) (wire b)
  | .shift t a => .shift (.inl t) (wire a)

def rebuild [Fintype X] [Fintype I] : C T Q I :=
  add (many fun x => spin (P.place x) (read P x)) (many (out P))

def main (x : X) (d : D) : Q → K := Panel.readMain K P x (fun q => f (d,q))
def side (i : Option I) (d : D) : Q → K := Panel.aux K P i (fun q => f (d,q))

variable [NeZero (Nat.card Q : K)]

theorem run_split (d : D) (a : Slice Q) (e : C T Q I) :
    run ρ keep f (split a e) d = (Nat.card Q : K) • Slice.cut K a (run ρ keep f e d) := by
  rw [split,run_sub,run_total,run_total,Slice.cut_apply,smul_sub]

theorem run_read (d : D) (x : X) :
    run ρ keep f (read P x) d = (Nat.card Q : K) • main P f x d := by
  rw [read,run_split,run_spin]; rfl

theorem run_out (d : D) (i : Option I) :
    run ρ keep f (out P i) d = (Nat.card Q : K) • side P f i d := by
  cases i
  · rw [out,run_total]; rfl
  · rw [out,run_split]; rfl

theorem run_wire (d : D) (q : Q) (e : Expr X T) :
    run ρ keep f (wire P e) d q = (Nat.card Q : K) *
      Expr.eval (Expr.trans K ρ) (fun x z => main P f x z q) e d := by
  induction e generalizing d with
  | atom x => rw [wire,run_read]; rfl
  | zero => rw [wire,Expr.eval,Pi.zero_apply,mul_zero]; rfl
  | sub a b ha hb =>
    rw [wire,run_sub,Pi.sub_apply,ha,hb,Expr.eval,Pi.sub_apply,mul_sub]
  | shift t e ih =>
    rw [wire,Expr.eval]
    simpa [run,Expr.eval,Expr.trans,mark] using ih (d * ρ t)

theorem run_rebuild [Fintype X] [Fintype I] (d : D) :
    run ρ keep f (rebuild P) d =
      (Nat.card Q : K) • P.assemble (fun x => main P f x d) (fun i => side P f i d) := by
  rw [rebuild,run_add,run_many,run_many]
  simp_rw [run_spin,run_read,run_out,map_smul]
  rw [Panel.assemble,smul_add,Finset.smul_sum,Finset.smul_sum]

end PadicBetti.Single
