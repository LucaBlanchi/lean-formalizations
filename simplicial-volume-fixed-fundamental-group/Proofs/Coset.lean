module

public import Proofs.Generator
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace DenseSpectrum

noncomputable section

abbrev X := Base ⧸ edge
def origin : X := ↑(1:Base)

def carry (g : Base) (x : X) := (Quotient.out (g • x))⁻¹ * (g * Quotient.out x)

theorem carry_mem (g : Base) (x : X) : carry g x ∈ edge := by
  apply QuotientGroup.eq.mp
  rw [QuotientGroup.out_eq']
  conv => lhs;rw [← QuotientGroup.out_eq' x]
  rfl

theorem carry_mul (g h : Base) (x : X) : carry (g*h) x = carry g (h • x) * carry h x := by
  simp [carry,mul_smul,mul_assoc]

variable (v : Profile)

def transport (g : Base) (x : X) :=
  defect v (Quotient.out (g • x)) + defect v (carry g x) - defect v (Quotient.out x)

theorem transport_mul (g h : Base) (x : X) :
    transport v (g*h) x = transport v g (h • x) + transport v h x := by
  unfold transport
  rw [carry_mul,edge_hom v _ _ (carry_mem g _) (carry_mem h _),mul_smul];ring

theorem fixed_origin {a : Base} (ha : a ∈ edge) : a • origin = origin := by
  change (↑(a * 1) : X) = ↑(1:Base)
  rw [mul_one]
  exact (QuotientGroup.eq.mpr (by simpa using ha)).symm

theorem transport_origin {a : Base} (ha : a ∈ edge) : transport v a origin = defect v a := by
  have he : Quotient.out origin ∈ edge := by
    have hh := QuotientGroup.eq.mp (show (↑(1:Base) : X) = ↑(Quotient.out origin)
      from (QuotientGroup.out_eq' _).symm)
    simpa using hh
  have h := edge_hom v _ _ he (carry_mem a origin)
  unfold carry at *
  unfold transport carry
  rw [fixed_origin ha, mul_inv_cancel_left,edge_hom v _ _ ha he] at h
  rw [fixed_origin ha]
  linarith

theorem transport_close (g : Base) (x : X) : |transport v g x - defect v g| ≤ 6 := by
  have h₁ := abs_le.mp (bounded_defect v g (Quotient.out x))
  have h₂ := abs_le.mp (bounded_defect v (Quotient.out (g • x)) (carry g x))
  have he : Quotient.out (g • x) * carry g x = g * Quotient.out x := mul_inv_cancel_left _ _
  rw [he] at h₂
  unfold transport
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def spread (x y : X) : ℝ := ⨆ g : Base, transport v g x - transport v g y

theorem gap_at (g : Base) (x y : X) : transport v g x - transport v g y ≤ 12 := by
  linarith [(abs_le.mp (transport_close v g x)).2,(abs_le.mp (transport_close v g y)).1]

theorem spread_above (g : Base) (x y : X) : transport v g x - transport v g y ≤ spread v x y :=
  le_ciSup (f := fun h => transport v h x - transport v h y) ⟨12,by rintro _ ⟨h,rfl⟩;exact gap_at v h _ _⟩ g

theorem spread_range (x y : X) : 0 ≤ spread v x y ∧ spread v x y ≤ 12 := by
  have h (z : X) : transport v 1 z = 0 := by
    have hh := transport_mul v 1 1 z
    rw [one_mul,one_smul] at hh
    linarith
  exact ⟨by simpa [h] using spread_above v 1 x y,ciSup_le (fun g => gap_at v g _ _)⟩

theorem spread_change (g : Base) (x y : X) :
    spread v (g • x) (g • y) = spread v x y - (transport v g x - transport v g y) := by
  apply le_antisymm
  · apply ciSup_le
    intro h
    linarith [transport_mul v h g x,transport_mul v h g y,spread_above v (h*g) x y]
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro h
    have e (z : X) : transport v h z = transport v (h*g⁻¹) (g • z) + transport v g z := by
      simpa using transport_mul v (h*g⁻¹) g z
    linarith [e x,e y,spread_above v (h*g⁻¹) (g • x) (g • y)]

def potential₂ (x y : X) := (spread v y x - spread v x y) / 2

theorem potential₂_bound (x y : X) : |potential₂ v x y| ≤ 6 := by
  unfold potential₂
  exact abs_le.mpr ⟨by linarith [spread_range v x y,spread_range v y x],
    by linarith [spread_range v x y,spread_range v y x]⟩

theorem potential₂_skew (x y : X) : potential₂ v y x = -potential₂ v x y := by
  unfold potential₂;ring

theorem potential₂_change (g : Base) (x y : X) :
    potential₂ v (g • x) (g • y) - potential₂ v x y = transport v g x - transport v g y := by
  unfold potential₂
  rw [spread_change v,spread_change v]
  ring

end
end DenseSpectrum
