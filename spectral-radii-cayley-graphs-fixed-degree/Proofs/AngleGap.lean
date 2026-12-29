module
public import Proofs.CosBounds
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

open scoped Real

theorem angle_cmp {n i : ℕ} {u z : ℝ} (pu : 0 < u) (hu : u ≤ z)
    (hi : n ≤ i) (hi' : (i:ℝ)+z ≤ 2*(n:ℝ)+1) :
    angle n u / 2 ≤ angle i z ∧ angle i z ≤ angle n u := by
  have pz := pu.trans_le hu
  have hh : (n:ℝ) ≤ i := by exact_mod_cast hi
  unfold angle
  constructor
  · rw [div_div] 
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  · gcongr

theorem angle_gap {n i j : ℕ} {u z w : ℝ} (pu : 0 < u) (hz : 0 < z) (hw : 0 < w)
    (hn : π ≤ n) (hz' : angle n u/2 ≤ angle i z ∧ angle i z ≤ angle n u)
    (hw' : angle n u/2 ≤ angle j w ∧ angle j w ≤ angle n u)
    {g : ℝ} (pg : 0 ≤ g) (eq : (j:ℝ)+w = i+z+g) :
    (angle n u)^3*g/2 ≤ π*(height j w - height i z) ∧
    π*(height j w - height i z) ≤ 16*(angle n u)^3*g := by
  have ha : angle n u ≤ 1/2 := by
    unfold angle
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine cos_bounds (by unfold angle;positivity) ha hz'.1 hz'.2 hw'.1 hw'.2 pg ?_
  have e := angle_eq hw j
  rw [show (j:ℝ)+2+w = (i:ℝ)+2+z+g by linarith] at e
  linear_combination 2 * angle j w * angle_eq hz i - 2 * angle i z * e

theorem bands_meet {u v : ℝ} (pu : 0 < u) (huv : u < v) {r : ℝ} (pr : 0 ≤ r)
    {m : ℕ} (hm : 32 ≤ (m:ℝ)*(v-u)) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ Icc n (n+1),
      r*height (n+1) u - r*height n u ≤ m*(r*height j v - r*height j u) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max π v))]
    with n hn
  rintro j ⟨hj,hj'⟩
  have hv := (le_max_right _ _).trans hn
  have hp := (le_max_left _ _).trans hn
  have hh : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hj'
  have lo := (angle_gap pu pu (pu.trans huv) hp
    (angle_cmp pu le_rfl hj (by linarith)) (angle_cmp pu huv.le hj (by linarith))
    (sub_nonneg.mpr huv.le) (by ring)).1
  have up := (angle_gap pu pu pu hp (angle_cmp pu le_rfl (le_refl n) (by linarith))
    (angle_cmp pu le_rfl (Nat.le_succ n) (by push_cast;linarith))
    zero_le_one (by push_cast;ring)).2
  rw [← mul_sub,← mul_sub,mul_left_comm (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ pr
  apply le_of_mul_le_mul_left _ Real.pi_pos
  have ht : 0 < angle n u := by unfold angle;positivity
  linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hm (pow_nonneg ht.le 3)]

end Rotor
end
end SpectralRadii.Walk
