module

public import Proofs.Geo.Tariff

/-! The quotient p-adic norm in integral units of p raised to one minus the precision. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

/-- The nonzero residue survives at a first level j+1. Its cost thereafter
is multiplied by p at each increase of precision. -/
def charge (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | b+1,x => if p^(b+1) ∣ x then 0 else max 1 (p * charge p b x)

def price (p b : ℕ) (x : ZMod (p^b)) := charge p b x.val

def quotientVolume (p b r k : ℕ) [NeZero r] :=
  (tariffVolume (price p b) r k : ℝ) / (p:ℝ)^(b-1)

lemma charge_zero (p b x : ℕ) : charge p b x = 0 ↔ p^b ∣ x := by
  cases b with
  | zero => simp [charge]
  | succ b =>
    rw [charge]
    split <;> omega

lemma charge_le (p b x : ℕ) (hp : 0 < p) : charge p b x ≤ p^(b-1) := by
  induction b with
  | zero => simp [charge]
  | succ b ih =>
    rw [charge,Nat.add_sub_cancel]
    split
    · exact Nat.zero_le _
    refine max_le (by exact Nat.one_le_pow _ _ hp) ?_
    cases b with
    | zero => simp [charge]
    | succ b =>
      rw [pow_succ']
      simpa using Nat.mul_le_mul_left p ih

lemma charge_mono (p b x y : ℕ) (t : ∀ i ≤ b, p^i ∣ y → p^i ∣ x) :
    charge p b x ≤ charge p b y := by
  induction b with
  | zero => simp [charge]
  | succ b ih =>
    rw [charge,charge]
    split_ifs with h g g
    · exact le_rfl
    · exact Nat.zero_le _
    · exact (h (t _ le_rfl g)).elim
    exact max_le_max le_rfl (Nat.mul_le_mul_left _ (ih fun i e => t i (by omega)))

lemma charge_max (p b x y z : ℕ)
    (t : ∀ i ≤ b, p^i ∣ x → p^i ∣ y → p^i ∣ z) :
    charge p b z ≤ max (charge p b x) (charge p b y) := by
  induction b with
  | zero => simp [charge]
  | succ b ih =>
    have u (a : ℕ) : p * charge p b a ≤ charge p (b+1) a := by
      rw [charge]
      split
      · rename_i h
        rw [(charge_zero _ _ _).mpr ((pow_dvd_pow _ (Nat.le_succ b)).trans h),mul_zero]
      exact le_max_right _ _
    have v := Nat.mul_le_mul_left p (ih fun i e => t i (by omega))
    rw [←Nat.mul_max_mul_left] at v
    have q := v.trans (max_le_max (u x) (u y))
    rw [charge]
    split
    · exact Nat.zero_le _
    rename_i h
    refine max_le ?_ q
    by_contra! a
    have l := (charge_zero p (b+1) x).mp (by omega)
    have g := (charge_zero p (b+1) y).mp (by omega)
    exact h (t _ le_rfl l g)

lemma lower_digits (p b : ℕ) [Fact p.Prime] (x : ZMod (p^b)) {i : ℕ} (e : i ≤ b) :
    p^i ∣ x.val ↔ ZMod.castHom (pow_dvd_pow p e) (ZMod (p^i)) x = 0 := by
  conv_rhs => rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]

def quotientFee (p : ℕ) [Fact p.Prime] (b : ℕ) : Tariff (ZMod (p^b)) where
  pay := price p b
  zero := by simp [price,charge_zero]
  pos x hx := by
    refine Nat.pos_of_ne_zero fun t => hx ?_
    have f := (charge_zero _ _ _).mp t
    rw [←ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr f
  add x y := by
    apply le_trans _ (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    apply charge_max
    intro i e
    rw [lower_digits _ _ _ e,lower_digits _ _ _ e,lower_digits _ _ _ e,map_add]
    intro u v
    rw [u,v,zero_add]

end CyclicBar.Geo
