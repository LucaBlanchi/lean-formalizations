module

public import Proofs.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EhrhartCaps

theorem cross_exists {a : ℕ} (ha : 0 < a) (c : Cone) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Cross a c ι) := by
  have hp : (0:ℝ) < a := by positivity
  have eq (n : ℕ) : ⌊(a:ℝ)⁻¹*n⌋ = ((n/a:ℕ):ℤ) := by
    rw [inv_mul_eq_div,Int.floor_div_natCast,Int.floor_natCast,Int.natCast_ediv]
  have pl : ∃ z : ℤ, (a:ℝ)⁻¹ * a^2 = z := by
    refine ⟨a,?_⟩
    rw [Int.cast_natCast];field_simp
  induction c with
  | ray => exact ⟨_,_,⟨rayCross a⟩⟩
  | A =>
    refine ⟨_,_,⟨intervalCross .A rfl 0 1 le_rfl one_pos ⟨0,by simp⟩ ⟨(a:ℤ)^2,by simp⟩ ?_⟩⟩
    intro n; simp [Cone.slice]
  | B =>
    refine ⟨_,_,⟨intervalCross .B rfl 0 (a:ℝ)⁻¹ le_rfl (by positivity) ⟨0,by simp⟩ pl ?_⟩⟩
    intro n; rw [eq];simp only [Cone.slice,zero_mul,Int.floor_zero,neg_zero,sub_zero];rw [←Nat.cast_one (R:=ℤ),←Nat.cast_add];exact Int.toNat_natCast _
  | C =>
    refine ⟨_,_,⟨intervalCross .C rfl (a:ℝ)⁻¹ (1+(a:ℝ)⁻¹) (by positivity) (by positivity)
      pl ⟨(a:ℤ)^2+a,?_⟩ ?_⟩⟩
    · push_cast; field_simp
    · intro n
      rw [add_mul,one_mul,Int.floor_natCast_add,eq,Cone.slice];omega
  | D =>
    refine ⟨_,_,⟨intervalCross .D rfl (a:ℝ)⁻¹ (2+(a:ℝ)⁻¹) (by positivity) (by positivity)
      pl ⟨2*(a:ℤ)^2+a,?_⟩ ?_⟩⟩
    · push_cast;field_simp
    · intro n
      rw [add_mul,show (2:ℝ)*n = ((2*n:ℕ):ℝ) by simp,Int.floor_natCast_add,eq,Cone.slice]
      omega
  | extend b _ ih =>
    obtain ⟨ι,_,⟨S⟩⟩ := ih
    exact ⟨_,_,⟨S.extend ha b⟩⟩
end EhrhartCaps
