module

public import Proofs.Penalty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped ComplexOrder

variable {t k b x s : ℝ}

theorem penalty_lower (ht : 0 < t) (hk : 0 < k) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hb : 0 < b) (ha : 0 ≤ k*(1-t)) (hab : k*(1-t) ≤ b) :
    let a := k*(1-t)
    let c := coefficient t k b x s
    (Real.sqrt (t*s)-Real.sqrt b)^2 ≤ penalty t k b *
      (t*s + (2*k*c*(1-x) - c^2*s*x) - 2*a + tangent t k x) + 4*(b-a) := by
  let d := tailored t k x
  let a := k*(1-t)
  let c := coefficient t k b x s
  let Q := t*s
  let v := (d-Q)^2/(Q+b)
  let h := 2*(d-a)+tangent t k x
  have he : 0 ≤ h ∧ (d-a)^2 ≤ k*(1+t)*h := shape_lower ht hk hx
  have hu : v+2*d ≤ Q+(2*k*c*(1-x)-c^2*s*x) := shape_upper ht hx hs hb k
  have hv : 0 ≤ v := by unfold v Q;positivity
  have hh : 4*((d-a)^2/b) ≤ 4*k*(1+t)/b*h := by
    rw [←mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [he.2]) hb.le
  apply (square_split (mul_nonneg ht.le hs) hb ha hab d).trans
  apply add_le_add_left
  have hs' : v+h ≤ Q+(2*k*c*(1-x)-c^2*s*x)-2*a+tangent t k x := by unfold h;linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs' (penalty_pos ht hk hb).le)
  change 2*v+4*((d-a)^2/b) ≤ (2+4*k*(1+t)/b)*(v+h)
  linarith [he.1,mul_nonneg (by positivity : 0 ≤ 4*k*(1+t)/b) hv]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ e : ℝ}

theorem rows_test (hp : 0 < p) (hq : p < 1) (B : Matrix κ ι ℂ)
    (U : Mat κ) (hu : U * Uᴴ = 1) (d c : κ → ℝ)
    (hb : B*Bᴴ = rotateDiag U d)
    (y : ℝ) (hy : y < 1) (hc : cross p B B = y*Fintype.card ι)
    (hk : k = (1-p*y)/(p*(1-y))) :
    ∑ i, (2*k*c i*(1-weights U (T p B) i)-c i^2*d i*weights U (T p B) i) ≤
      k*p*y*Fintype.card ι := by
  let r := y/(1-y)
  let L := rotateDiag U c * B
  have h := average_test ⟨hp.le,hq.le⟩ B L 1 r
  have hr : 1 + (1-p)*r = k*p := by
    rw [hk];unfold r;field_simp [(sub_pos.mpr hy).ne'];ring
  have he : (1:ℝ)^2*cross p B B+(1-p)*r^2*(Fintype.card ι - cross p B B) = k*p*y*Fintype.card ι := by
    rw [hc,←hr]
    have hr' : r*(1-y) = y := div_mul_cancel₀ _ (sub_pos.mpr hy).ne'
    linarith [congrArg (fun z => z*(1-p)*r*Fintype.card ι) hr']
  have hu' : 2*(1+(1-p)*r)*cross p B L = ∑ i, 2*k*c i*(1-weights U (T p B) i) := by
    rw [hr,←mul_assoc 2,mul_assoc _ p,rotate_cross U c hu,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hu',←sub_add_eq_sub_sub,he] at h
  rw [sum_sub_distrib,←rotate_energy U hu c d _ _ hb]
  change _ - rt (Lᴴ*T p B*L) ≤ _
  linarith

end ManovaMoments
