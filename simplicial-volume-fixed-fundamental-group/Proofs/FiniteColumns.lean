module

public import Proofs.Bounded
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace DenseSpectrum

open Set

variable {G : Type*} [Group G]

def FiniteColumns (f : G → G → ℝ) : Prop :=
  ∀ y, (range fun x => f x y).Finite

/-- A common denominator for all generator increments after projecting to Q. -/
theorem clear_denominators {S : Set ℚ} (h : S.Finite) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ S, ∃ z : ℤ, (d:ℚ)*x = z := by
  obtain ⟨n,hn⟩ := (h.image Rat.den).bddAbove
  refine ⟨n.factorial,Nat.factorial_pos _,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := Nat.dvd_factorial x.den_pos (hn (mem_image_of_mem _ hx))
  refine ⟨x.num * m,?_⟩
  rw [hm, Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num]
  simp

theorem finite_columns_obstruction [Group.FG G] (u : G → ℝ) (hu : FiniteColumns (δ u))
    (h₀ : u 1 = 0) : ¬ ∀ n : ℕ, ∃ g, u g = ((n:ℝ) + n)⁻¹ := by
  intro h
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  obtain ⟨S,hs,hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have he (y : G) : (range fun x => π (u (x*y) - u x)).Finite := by
    refine ((hu y).image (fun z => π (u y - z))).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨δ u x y,⟨x,rfl⟩,by simp [δ]; ring⟩
  obtain ⟨d,hd,hd'⟩ := clear_denominators (hf.biUnion (fun y _ => he y))
  have hg (y : G) : ∀ x, ∃ z : ℤ, (d:ℚ) * π (u (x*y) - u x) = z := by
    have hh : y ∈ Subgroup.closure S := by rw [hs];trivial
    induction hh using Subgroup.closure_induction with
    | mem y hy => exact fun x => hd' _ (mem_iUnion₂.mpr ⟨y,hy,mem_range_self x⟩)
    | one => exact fun x => ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      intro x
      obtain ⟨z,hz⟩ := ha x
      obtain ⟨w,hw⟩ := hb (x*a)
      refine ⟨z+w,?_⟩
      rw [← mul_assoc,Int.cast_add,← hz,← hw,← mul_add,← map_add]
      congr 2
      ring
    | inv a _ ha =>
      intro x
      obtain ⟨z,hz⟩ := ha (x*a⁻¹)
      refine ⟨-z,?_⟩
      rw [Int.cast_neg,← hz, inv_mul_cancel_right,← mul_neg,← map_neg,neg_sub]
  obtain ⟨g,he⟩ := h d
  obtain ⟨z,hz⟩ := hg g 1
  rw [one_mul,h₀,sub_zero] at hz
  have hh : (d+d) • u g = 1 := by
    rw [nsmul_eq_mul,Nat.cast_add,he]
    exact mul_inv_cancel₀ (by positivity)
  have hx := congrArg π hh
  rw [map_nsmul,hπ,nsmul_eq_mul,Nat.cast_add,add_mul,hz] at hx
  have hy : z+z = 1 := by exact_mod_cast hx
  omega

end DenseSpectrum
