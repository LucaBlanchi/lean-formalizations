module

public import Proofs.Universal
public import Mathlib.Computability.Primrec.List

@[expose] public noncomputable section

namespace ProfiniteFibres

abbrev Signed := ℕ × ℕ
abbrev Coordinates := Signed × Signed

def val (x : Signed) : ℤ := x.1 - (x.2 : ℤ)
def read (p : Coordinates) : Plane := .ofAdd (Line.vec (val p.1) (val p.2))
def read4 (p : Coordinates × Coordinates) : RankFour := (read p.1, read p.2)

namespace Arithmetic

def plus (x y : Signed) : Signed := (x.1+y.1,x.2+y.2)
def times (x y : Signed) : Signed := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def enc (x : ℤ) : Signed := (x.toNat,(-x).toNat)
def coords (p : Plane) : Coordinates := (enc (p.toAdd 0),enc (p.toAdd 1))

@[simp] lemma val_plus (x y : Signed) : val (plus x y) = val x + val y := by
  simp [plus,val]; ring

@[simp] lemma val_times (x y : Signed) : val (times x y) = val x * val y := by
  simp [times,val]; ring

@[simp] lemma val_enc (x : ℤ) : val (enc x) = x := by unfold enc val; simp

lemma add : Primrec₂ plus := (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))

lemma mul : Primrec₂ times := by
  unfold Primrec₂ times
  apply Primrec.pair <;> apply Primrec.nat_add.comp <;> apply Primrec.nat_mul.comp <;>
    first | exact Primrec.fst.comp Primrec.fst | exact Primrec.snd.comp Primrec.fst
          | exact Primrec.fst.comp Primrec.snd | exact Primrec.snd.comp Primrec.snd

def basis (x y : ℤ) : Plane := .ofAdd (Line.vec x y)

lemma split (p : Coordinates) :
    read p = basis 1 0 ^ val p.1 * basis 0 1 ^ val p.2 := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> simp [read,basis]

def column (A : MulAut Plane) (i : Fin 2) (p : Coordinates) :=
  plus (times p.1 (enc ((A (basis 1 0)).toAdd i))) (times p.2 (enc ((A (basis 0 1)).toAdd i)))

def action (A : MulAut Plane) (p : Coordinates) : Coordinates := (column A 0 p,column A 1 p)

theorem read_action (A : MulAut Plane) (p : Coordinates) :
    read (action A p) = A (read p) := by
  rw [split p,map_mul,map_zpow,map_zpow]
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> simp [read,action,column]

lemma prim_action (A : MulAut Plane) : Primrec (action A) := by
  unfold action column
  apply Primrec.pair <;> apply add.comp <;> apply mul.comp <;>
    first | exact Primrec.fst | exact Primrec.snd | apply Primrec.const

lemma lookup {X Y : Type} [Finite X] [Primcodable X] [Primcodable Y] {D : Type}
    [Primcodable D] [Inhabited D] (f : X → Y → D) (h : ∀ i, Primrec (f i)) : Primrec₂ f := by
  classical
  have hh (S : Set X) (hs : S.Finite) :
      Primrec₂ (fun i j => if i ∈ S then f i j else default) := by
    induction S,hs using Set.Finite.induction_on with
    | empty => simpa [Primrec₂] using (Primrec.const (α:=X × Y) (default:D))
    | @insert i S _ _ ih =>
      apply (Primrec.ite (Primrec.eq.comp (Primrec.fst (β:=Y)) (Primrec.const i))
        ((h i).comp Primrec.snd) ih).of_eq
      rintro ⟨x,y⟩
      by_cases he : x = i <;> simp [he]
  simpa [Primrec₂] using hh Set.univ (Set.finite_univ)

end Arithmetic

end ProfiniteFibres
