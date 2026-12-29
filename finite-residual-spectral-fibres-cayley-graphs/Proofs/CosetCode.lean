module
public import Proofs.Distinguish
public import Mathlib.Basic.Countable.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)

abbrev Label := Bool × Bool
abbrev Code (G : Type) := Σ n : ℕ, Fin n × (Label → Fin n → Fin n × G)

variable {G H : Type} [Group G] [Group H]

def word (l : Label) : P := FreeGroup.mk [l]

def run {n : ℕ} (T : Label → Fin n → Fin n × G) (a : Fin n) : List Label → Fin n × G
  | [] => (a,1)
  | b::w => let p := run T a w; let z := T b p.1; (z.1,z.2*p.2)

def decodes (c : Code G) : Set P := {w | run c.2.2 c.2.1 w.toWord = (c.2.1,1)}

theorem encoding (t : P →* H) (K : Subgroup H) [K.FiniteIndex] (φ : K →* G)
    (inj : Function.Injective φ) : ∃ c : Code G, decodes c = t.ker := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (H ⧸ K)
  let idx (h : H) := e (h : H ⧸ K)
  let R (i : Fin n) := (e.symm i).out
  have inv (i : Fin n) : idx (R i) = i := by
    change e ((Quotient.out (e.symm i) : H) : H ⧸ K) = i
    rw [show ((Quotient.out (e.symm i) : H) : H ⧸ K) = e.symm i from Quotient.out_eq' _,e.apply_symm_apply]
  let a := idx 1
  let next (b : Label) (i : Fin n) := idx (t (word b) * R i)
  have m (b : Label) (i : Fin n) : (R (next b i))⁻¹ * (t (word b) * R i) ∈ K :=
    QuotientGroup.eq.mp (e.injective (inv _))
  let k (b : Label) (i : Fin n) : K := ⟨_,m b i⟩
  let T (b : Label) (i : Fin n) := (next b i,φ (k b i))
  have good (w : List Label) : ∃ z : K, t (FreeGroup.mk w)*R a = R (run T a w).1 * z.val ∧
      (run T a w).2 = φ z := by
    induction w with
    | nil => exact ⟨1,by rw [← FreeGroup.one_eq_mk,map_one,one_mul,Subgroup.coe_one,mul_one]; rfl,
        (map_one φ).symm⟩
    | cons b w ih =>
      obtain ⟨z,hz,he⟩ := ih
      let i := (run T a w).1
      refine ⟨k b i*z,?_,?_⟩
      · change t (word b * FreeGroup.mk w)*R a = R (next b i) * ((R (next b i))⁻¹ * (t (word b)*R i) * z.val)
        rw [map_mul,mul_assoc,hz,← mul_assoc,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
      change φ (k b i) * (run T a w).2 = _
      rw [he,map_mul]
  refine ⟨⟨n,a,T⟩,?_⟩
  ext w
  change run T a w.toWord = (a,1) ↔ t w = 1
  obtain ⟨z,hz,he⟩ := good w.toWord
  rw [FreeGroup.mk_toWord] at hz
  constructor
  · intro h
    rw [h] at hz he
    have e : z = 1 := inj (he.symm.trans (map_one φ).symm)
    rw [e,Subgroup.coe_one,mul_one] at hz
    exact mul_right_cancel (hz.trans (one_mul _).symm)
  intro h
  rw [h,one_mul] at hz
  have eq : (run T a w.toWord).1 = a := by
    refine (inv _).symm.trans (Eq.trans ?_ (inv a))
    apply congrArg e
    apply QuotientGroup.eq.mpr
    rw [hz,inv_mul_cancel_left]
    exact z.property
  rw [eq] at hz
  have ez : z = 1 := Subtype.ext (mul_left_cancel (hz.symm.trans (mul_one _).symm))
  exact Prod.ext eq (he.trans (by rw [ez,map_one]))
end FiniteResidual
