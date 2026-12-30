module

public import Proofs.Geo.Kernel3

/-! The integral order of the carry on the finite model bounds the precision. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {ι J : Type} [Fintype ι] {r : ℕ} [NeZero r]

variable {p : ℕ} [Fact p.Prime] {v : ι → A} {t : ι → Tet r}

def primitiveCup (x : ZMod r → ℤ) : Word (ZMod r) → A
  | a::b::_ => (x a : A) * (b.val : A)
  | _ => 0

omit [Fintype ι] in lemma modulus_eval {q : ℕ} (d : q ∣ r) (φ : A →+* ZMod q) (i : ι)
    {x : ZMod r → ℤ} {b : ℤ} (e : matrix2 t *ᵥ x = b • eachCarry t) :
    φ (signed (primitiveCup x) (listTet (t i))) =
      b * φ (tests (fun _ : Fin 1 => false) (listTet (t i))) := by
  let u := t i
  have a : sides (u.1,u.2.1) ⬝ᵥ x = b * (digit u.1 u.2.1 : ℤ) :=
    congrFun e (some (faceIndex t (i,3)))
  rw [sides_eq] at a
  have y := congrArg (Int.cast : ℤ → ZMod q) a
  dsimp only at y
  push_cast at y
  have z := congrArg (Nat.cast : ℕ → ZMod q) (add_digit u.2.1 u.2.2)
  push_cast at z
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr d,zero_mul,add_zero] at z
  rw [signed_tet,signs_eq,←degree3_eq]
  change φ (primitiveCup x [u.2.1,u.2.2] - primitiveCup x [u.1+u.2.1,u.2.2] +
    primitiveCup x [u.1,u.2.1+u.2.2] - primitiveCup x [u.1,u.2.1]) = b * φ (degree3 u)
  simp only [primitiveCup,map_sub,map_add,map_mul,map_intCast,map_natCast,degree3,
    Int.cast_mul,Int.cast_natCast,z]
  linear_combination (u.2.2.val : ZMod q) * y

lemma modulus_dvd {q : ℕ} (d : q ∣ r) (φ : A →+* ZMod q)
    (h : Presented univ v (listTet ∘ t) 1) {x : ZMod r → ℤ} {b : ℤ}
    (e : matrix2 t *ᵥ x = b • eachCarry t) : (q:ℤ) ∣ b := by
  have f := congrArg φ (h.closed (primitiveCup x))
  have g : (b:ZMod q) * φ (dataValue univ v (listTet ∘ t) (tests (fun _ : Fin 1 => false))) = 0 := by
    refine Eq.trans ?_ (f.trans (map_zero φ))
    simp only [dataValue,map_sum,map_mul,mul_sum,Function.comp_apply,modulus_eval d φ _ e,
      mul_left_comm (b:ZMod q)]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((h.detects.map φ).mul_left_eq_zero.mp g)

lemma tetra_bound {q : ℕ} (d : q ∣ r) (φ : A →+* ZMod q)
    (h : Presented univ v (listTet ∘ t) 1) (l : Local A p) (e : p ∣ r)
    (m : Minimal3 A r (Fintype.card ι)) (u : ∀ i, v i ≠ 0) : q ≤ 2^(Fintype.card ι + 1) := by
  obtain ⟨b,x,g,f,w⟩ := lattice_bound _ (matrix2_double t)
    (Int.natCast_ne_zero.mpr (NeZero.ne r)) (carry_eq t)
  have s := Int.natAbs_dvd_natAbs.mpr (modulus_dvd d φ h w)
  rw [Int.natAbs_natCast] at s
  apply (Nat.le_of_dvd (Int.natAbs_pos.mpr g) s).trans
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (sides_rank h l e m u))
  rw [Int.abs_eq_natAbs] at f
  exact_mod_cast f

end CyclicBar.Geo
