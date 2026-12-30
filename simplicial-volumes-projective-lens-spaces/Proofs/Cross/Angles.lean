module

public import Proofs.Cross.Tile

/-! Two choices of reference angle avoid ties for the largest real part. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

open scoped ComplexConjugate

lemma equidistant {z w : ℂ} (e : z.re = w.re) (g : ‖z‖ = ‖w‖) (h : z ≠ w) :
    z = conj w := by
  have v : z.im ≠ w.im := fun t => h (Complex.ext e t)
  have f : Complex.normSq z = Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,g]
  rw [Complex.normSq_apply,Complex.normSq_apply,e] at f
  apply Complex.ext
  · simpa using e
  rw [Complex.conj_im]
  rcases lt_or_gt_of_ne v with t|t <;> nlinarith

lemma untied (z : ℂ) (e : z^r ≠ (conj z)^r) :
    ∃ a : ZMod r, ∀ b : ZMod r, b ≠ 0 →
      (phase (expand b) * (phase (expand a) * z)).re < (phase (expand a) * z).re := by
  have v : z ≠ 0 := by rintro rfl;simp at e
  obtain ⟨a,_,h⟩ := exists_max_image (univ : Finset (ZMod r))
    (fun a => (phase (expand a) * z).re) univ_nonempty
  refine ⟨a,fun b hb => ?_⟩
  have u := h (b+a) (mem_univ _)
  rw [expand_add,phase_add,mul_assoc] at u
  refine lt_of_le_of_ne u ?_
  intro f
  have j : phase (expand b) * (phase (expand a) * z) ≠ phase (expand a) * z := by
    intro q
    exact phase_ne (expand_ne hb) (mul_right_cancel₀
      (mul_ne_zero (norm_ne_zero_iff.mp (by rw [phase_norm];exact one_ne_zero)) v)
      (q.trans (one_mul _).symm))
  have g := equidistant f (by rw [norm_mul,phase_norm,one_mul]) j
  apply e
  have q := congrArg (· ^ r) g
  simpa only [mul_pow,phase_pow,one_mul,←map_pow] using q

lemma off_axis (r : ℕ) [NeZero r] :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, z ≠ 0 → z^r ≠ (conj z)^r ∨
      (u*z)^r ≠ (conj (u*z))^r := by
  obtain ⟨u,h,v⟩ := circle_root (2*r) (-1) (by simp)
  refine ⟨u,h,fun z e => or_iff_not_imp_left.mpr fun t j => ?_⟩
  rw [not_ne_iff] at t
  rw [map_mul,mul_pow,mul_pow,←t] at j
  have f := mul_right_cancel₀ (pow_ne_zero _ e) j
  have q : u * conj u = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h];simp
  have b : u^(2*r) = 1 := by
    rw [two_mul,pow_add]
    conv_lhs => rhs;rw [f]
    rw [←mul_pow,q,one_pow]
  exact (by norm_num : (-1:ℂ) ≠ 1) (v.symm.trans b)

end CyclicBar.Geo
