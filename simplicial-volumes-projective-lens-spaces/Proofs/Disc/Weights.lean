module

public import Proofs.Disc.Upper

/-! Roots of unity and the weight-r action in the fibre coordinate. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

open Complex

lemma phase_exp_nat (n : ℕ) :
    phase (expand (n:ZMod r)) = exp ((n:ℂ) * (2 * Real.pi * Complex.I) / r) := by
  rw [phase_standard,ray]
  apply congrArg exp
  push_cast
  ring

lemma phase_exp_int (n : ℤ) :
    phase (expand (n:ZMod r)) = exp ((n:ℂ) * (2 * Real.pi * Complex.I) / r) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using phase_exp_nat (r:=r) n
  | negSucc n =>
    have e : phase (expand ((Int.negSucc n):ZMod r)) *
        phase (expand ((n+1:ℕ):ZMod r)) = 1 := by
      rw [←phase_add,←expand_add]
      simp
    rw [phase_exp_nat] at e
    apply mul_right_cancel₀ (Complex.exp_ne_zero ((↑(n+1:ℕ):ℂ) * (2 * Real.pi * Complex.I) / r))
    rw [e,←Complex.exp_add]
    simp
    ring_nf
    simp

lemma phase_pow (x : ZMod r) : phase (expand x)^r = 1 := by
  have t := phase_exp_nat (r:=r) x.val
  rw [ZMod.natCast_zmod_val] at t
  rw [t,←exp_nat_mul,Complex.exp_eq_one_iff]
  exact ⟨x.val,by push_cast;rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne r)]⟩

lemma all_phase {z : ℂ} (e : z^r = 1) : ∃ x : ZMod r, phase (expand x) = z := by
  have v : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne r)] at e
    exact zero_ne_one e
  have q : exp ((r:ℂ)*log z) = 1 := by rw [exp_nat_mul,exp_log v,e]
  obtain ⟨n,h⟩ := Complex.exp_eq_one_iff.mp q
  exact ⟨n,by rw [phase_exp_int,←h,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne r),exp_log v]⟩

lemma circle_root (r : ℕ) [NeZero r] (z : ℂ) (e : ‖z‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u^r = z := by
  let u := exp (log z / r)
  have f : u^r = z := by
    unfold u
    rw [←exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne r),
      exp_log (by intro h;rw [h,norm_zero] at e;exact zero_ne_one e)]
  exact ⟨u,(pow_left_inj₀ (norm_nonneg u) zero_le_one (NeZero.ne r)).mp
    (by rw [←norm_pow,f,e,one_pow]),f⟩

end CyclicBar.Geo
