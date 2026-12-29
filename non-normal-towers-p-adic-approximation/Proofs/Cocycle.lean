module

public import Proofs.Orbits

/- The voltage on each chosen component is the stable-letter height,
divided by its image index. This construction avoids Kurosh. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical

variable {B Q : Type} [Group B] [Group Q] {p k : ℕ}

structure Decoration (B Q : Type) [Group B] [Group Q] (p : ℕ) where
  proj : B →* Q
  φ : Height B
  k : ℕ
  exact : ExactLevel p φ proj k
  chosen : Set (Orbits (base proj))

namespace Decoration
variable (d : Decoration B Q p)

def orbit (x : Q) : Orbits (base d.proj) := cls (base d.proj) x

lemma same (g : B) (x : Q) : d.orbit (d.proj g * x) = d.orbit x := cls_move _ g x

def transfer (x : Q) : B :=
  ((same_iff _ (d.orbit x).out x).mp (cls_out (d.orbit x))).choose

lemma transfers (x : Q) : d.proj (d.transfer x) * (d.orbit x).out = x :=
  ((same_iff _ (d.orbit x).out x).mp (cls_out (d.orbit x))).choose_spec

def raw (g : B) (x : Q) :=
  ht d.φ g + ht d.φ (d.transfer x) - ht d.φ (d.transfer (d.proj g*x))

lemma divisible (g : B) (x : Q) : (p : ℤ)^d.k ∣ d.raw g x := by
  let a := (d.transfer (d.proj g*x))⁻¹*g*d.transfer x
  have ha : d.proj a = 1 := by
    unfold a
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one]
    apply mul_right_cancel (b := (d.orbit x).out)
    rw [← d.same g x, d.transfers, d.same, mul_assoc, d.transfers]
  convert d.exact.divides a ha using 1
  unfold raw a
  rw [ht_mul, ht_mul, ht_inv]
  ring

def voltage (g : B) (x : Q) : ZMod p :=
  if d.orbit x ∈ d.chosen then ((d.raw g x / (p : ℤ)^d.k : ℤ) : ZMod p) else 0

lemma zero (g : B) (x : Q) (hx : d.orbit x ∉ d.chosen) : d.voltage g x = 0 := ite_eq_right hx

lemma ker_voltage (g : B) (x : Q) (hg : d.proj g = 1) (hx : d.orbit x ∈ d.chosen) :
    d.voltage g x = ((ht d.φ g / (p : ℤ)^d.k : ℤ) : ZMod p) := by
  simp [voltage,hx,raw,hg]

lemma cocycle (g h : B) (x : Q) :
    d.voltage (g*h) x = d.voltage g (d.proj h*x) + d.voltage h x := by
  have he : d.raw (g*h) x = d.raw g (d.proj h*x) + d.raw h x := by
    rw [raw,raw,raw,map_mul,ht_mul,mul_assoc]
    ring
  unfold voltage
  rw [d.same]
  split
  · rw [he, Int.add_ediv_of_dvd_left (d.divisible _ _), Int.cast_add]
  · simp

lemma voltage_one (x : Q) : d.voltage 1 x = 0 := by
  have h := d.cocycle 1 1 x
  simp only [one_mul, map_one] at h
  exact left_eq_add.mp h

def update (g : B) (z : Q × ZMod p) : Q × ZMod p :=
  (d.proj g*z.1,d.voltage g z.1 + z.2)

lemma update_mul (g h : B) (z : Q × ZMod p) :
    d.update (g*h) z = d.update g (d.update h z) := by
  simp [update,d.cocycle,mul_assoc,add_assoc]

lemma update_one (z : Q × ZMod p) : d.update 1 z = z := by simp [update,d.voltage_one]

def lift : Motion B (Q × ZMod p) where
  toFun g :=
    { toFun := d.update g
      invFun := d.update g⁻¹
      left_inv := fun z => by rw [← d.update_mul, inv_mul_cancel, d.update_one]
      right_inv := fun z => by rw [← d.update_mul, mul_inv_cancel, d.update_one] }
  map_one' := Equiv.ext d.update_one
  map_mul' g h := Equiv.ext (d.update_mul g h)

lemma lift_apply (g : B) (x : Q) (z : ZMod p) :
    d.lift g (x,z) = (d.proj g*x, d.voltage g x + z) := rfl

end Decoration

end NonNormalTower
