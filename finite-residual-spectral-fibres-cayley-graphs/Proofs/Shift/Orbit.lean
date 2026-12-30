module
public import Proofs.Shift.Normalize

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

lemma base_line {x y : P} (h : Same (act x base) (act y base)) : x = y := by
  rcases h with e|e
  · exact orbit_inj e
  have H := (congruent x base).1
  have T := (congruent y base).1
  rw [e,Prod.fst_neg] at H
  change _ = 1 at H T
  omega

lemma scale_dir {v : Plane} {k : ℕ} (h : gcd v = 1) (hk : k ≠ 0) :
    primitive (k • v) = v := by
  have he := scale_primitive (k • v)
  rw [gcd_scale,h,mul_one] at he
  exact nsmul_right_injective hk he

variable (u : Bits) (r s : P → Bool)

lemma mark1 {v : Plane} (h : gcd v = 1) : lit u r v ↔ hit v e₁ := by
  simp [lit,h]
lemma mark2 {v : Plane} (h : gcd v = 1) : lit u r ((2:ℕ) • v) ↔ hit v e₂ := by
  simp only [lit,scale_dir h (by decide : (2:ℕ) ≠ 0),gcd_scale,h];norm_num
lemma mark3 {v : Plane} (h : gcd v = 1) : lit u r ((3:ℕ) • v) ↔ hit v base := by
  simp only [lit,scale_dir h (by decide : (3:ℕ) ≠ 0),gcd_scale,h];norm_num
lemma mark4 {v : Plane} (h : gcd v = 1) : lit u r ((4:ℕ) • v) ↔ signalAt r v := by
  simp only [lit,scale_dir h (by decide : (4:ℕ) ≠ 0),gcd_scale,h];norm_num

lemma signal_exact (x : P) : signalAt r (act x base) ↔ r x = true := by
  refine ⟨?_,fun h => ⟨x,Or.inl rfl,h⟩⟩
  rintro ⟨y,e,h⟩
  rwa [base_line e]

lemma at_orbit (x : P) :
    bit (paint u r) ((4:ℕ) • act x base) = 1 ↔ r x = true := by
  rw [reduced,mark4 u r (by rw [gcd_auto,base_gcd]),signal_exact]

lemma decode (A : Plane ≃+ Plane) (h : ∀ v, bit (paint u r) v = bit (paint u s) (A v)) :
    ∃ x : P, Move r s x := by
  have he (v : Plane) : lit u r v ↔ lit u s (A v) := by
    rw [← reduced,← reduced,h]
  have hi (v : Plane) : hit v v := ⟨1,Or.inl (act_one _).symm⟩
  have h₁ := he e₁
  rw [mark1 u r first_gcd,mark1 u s (by rw [gcd_auto,first_gcd])] at h₁
  have h₂ := he ((2:ℕ) • e₂)
  rw [mark2 u r last_gcd,map_nsmul,mark2 u s (by rw [gcd_auto,last_gcd])] at h₂
  have h₃ := he ((3:ℕ) • base)
  rw [mark3 u r base_gcd,map_nsmul,mark3 u s (by rw [gcd_auto,base_gcd])] at h₃
  obtain ⟨x,hx⟩ := marker A (h₁.mp (hi _)) (h₂.mp (hi _)) (h₃.mp (hi _))
  refine ⟨x,fun y => ?_⟩
  have h₄ := he ((4:ℕ) • act y base)
  rw [mark4 u r (by rw [gcd_auto,base_gcd]),signal_exact,map_nsmul] at h₄
  have hh : lit u s ((4:ℕ) • A (act y base)) ↔ lit u s ((4:ℕ) • act (x*y) base) := by
    rw [act_mul]
    rcases hx (act y base) with e|e
    · rw [e]
    rw [e,smul_neg,lit_neg]
  rw [hh,mark4 u s (by rw [gcd_auto,base_gcd]),signal_exact] at h₄
  exact Bool.eq_iff_iff.mpr h₄

end FiniteResidual.Shift
