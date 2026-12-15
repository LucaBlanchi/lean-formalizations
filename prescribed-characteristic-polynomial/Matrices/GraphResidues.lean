module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section


/-! A rank-one family over arbitrary residue rings for the lower bound on flags. -/
namespace Matrices
open Matrix
noncomputable section

abbrev GraphCode (q l k : ℕ) := (ZMod q)ˣ × (Fin l → ZMod q) × (Fin k → ZMod q)

variable {q l k : ℕ}

def graphU (c : GraphCode q l k) : Fin (l+1) → ZMod q := Fin.cons c.1.val c.2.1
def graphV (c : GraphCode q l k) : Fin (k+1) → ZMod q := Fin.cons 1 c.2.2
def graphResidue (c : GraphCode q l k) := vecMulVec (graphU c) (graphV c)

@[simp] theorem graphResidue_first (c : GraphCode q l k) (i : Fin (l+1)) :
    graphResidue c i 0 = graphU c i := by
  simp [graphResidue, vecMulVec, graphV]

theorem graphResidue_injective : Function.Injective (graphResidue (q := q) (l := l) (k := k)) := by
  rintro ⟨a,u,v⟩ ⟨b,w,z⟩ h
  have ha : a = b := by
    apply Units.ext
    simpa [graphU] using Matrix.ext_iff.mpr h 0 0
  subst b
  have hu : u = w := by
    funext i
    simpa [graphU] using Matrix.ext_iff.mpr h i.succ 0
  subst w
  have hv : v = z := by
    funext j
    apply a.isUnit.mul_right_inj.mp
    simpa [graphResidue, vecMulVec, graphU, graphV] using Matrix.ext_iff.mpr h 0 j.succ
  rw [hv]

theorem graphResidue_range (c : GraphCode q l k) :
    Set.range (graphResidue c).mulVec = Set.range (fun a : ZMod q => fun i => graphU c i * a) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨graphV c ⬝ᵥ x, (vecMulVec_mulVec (graphU c) (graphV c) x).symm⟩
  · rintro ⟨a,rfl⟩
    refine ⟨Pi.single 0 a, ?_⟩
    rw [Matrix.mulVec_single]
    funext i
    change graphResidue c i 0 * a = _
    rw [graphResidue_first]

variable [NeZero q]

theorem graphCode_card : Fintype.card (GraphCode q l k) = Nat.totient q * q^(l+k) := by
  simp only [GraphCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card_units_eq_totient, ZMod.card, pow_add]

theorem graphResidue_card : Nat.card (Set.range (graphResidue (q := q) (l := l) (k := k))) =
    Nat.totient q * q^(l+k) := by
  rw [Nat.card_range_of_injective graphResidue_injective, Nat.card_eq_fintype_card, graphCode_card]

theorem graphResidue_image_card (c : GraphCode q l k) :
    Nat.card (Set.range (graphResidue c).mulVec) = q := by
  rw [graphResidue_range, Nat.card_range_of_injective, Nat.card_eq_fintype_card, ZMod.card]
  intro a b h
  apply c.1.isUnit.mul_right_inj.mp
  simpa [graphU] using congrFun h 0

end
end Matrices
