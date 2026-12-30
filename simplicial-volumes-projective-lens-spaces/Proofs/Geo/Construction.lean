module

public import Proofs.Geo.Addition

/-! The short filling of the lens-space relation has carry exactly one. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

omit [NeZero r] in lemma fill_to_boundary {B : Batch (ZMod r × ZMod r)} (h : FillsLoop 1 r B) :
    Boundary (B.add (Batch.point (0,0))) 1 r := by
  intro f
  rw [Batch.apply_add,Batch.apply_point,h f,add_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  ring

lemma carry_value {B : Batch (ZMod r × ZMod r)} (e : 1 < r) (h : Boundary B 1 r) :
    Once B := by
  have t := h (fun x => (x.val:ℤ))
  have g : (fun y : ZMod r × ZMod r =>
      (y.1.val:ℤ)+y.2.val-(y.1+y.2).val) =
      fun y => (r:ℤ) * digit y.1 y.2 := by
    funext y
    have d := congrArg (Nat.cast : ℕ → ℤ) (add_digit y.1 y.2)
    push_cast at d
    linarith
  rw [g,Batch.factor,ZMod.val_one'' e.ne',Nat.cast_one] at t
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne r)) t

lemma small_fill (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ∃ B : Batch (ZMod (p^a) × ZMod (p^a)), Boundary B 1 (↑(p^a:ℕ)) ∧ ∀ ω : Fee,
      B.fee ω ≤ 1 + (2 * Real.logb 2 p) * ∑ i ∈ range a, ω.val ((p:ℤ)^i) := by
  obtain ⟨B,h,t⟩ := power_blocks (1 : ZMod (p^a)) p (Fact.out : p.Prime).pos a
  refine ⟨_,fill_to_boundary h,fun ω => ?_⟩
  rw [Batch.fee_add,add_comm]
  exact add_le_add (Batch.fee_point _ _) (t ω)

lemma log_prime (p : ℕ) [Fact p.Prime] : 1 ≤ Real.logb 2 p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  simpa only [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using
    Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) h

lemma construction (p : ℕ) [Fact p.Prime] (a k : ℕ) (ha : 0 < a) :
    ∃ C : Batch (Word (ZMod (p^a))), Integral C k ∧ ∀ ω : Fee,
      C.fee ω ≤ pairings (k+1) *
        (1 + 2 * Real.logb 2 p * ∑ i ∈ range a, ω.val ((p:ℤ)^i)) ^ k := by
  obtain ⟨B,h,t⟩ := small_fill p a
  have e := order_gt (dvd_pow_self p ha.ne')
  refine ⟨_,shuffle_integral B h (carry_value e h) e k,fun ω => ?_⟩
  exact (cycle_fee ω B 1 k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (B.nn ω) (t ω) k) (by positivity))

lemma survival_sum (a b p : ℕ) :
    ∑ i ∈ range a, (supportFee (ZMod (p^b))).val ((p:ℤ)^i) ≤ min a b := by
  have t : ∑ i ∈ range a, (supportFee (ZMod (p^b))).val ((p:ℤ)^i) ≤
      ∑ i ∈ range a, if i < b then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro i _
    split
    · exact Fee.small _ _
    · rename_i h
      have g : ((p:ℤ)^i : ℤ) = ↑(p^i:ℕ) := by simp
      simp only [supportFee,g,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr
        (pow_dvd_pow _ (not_lt.mp h)),ite_true,le_refl]
  rw [←sum_filter,show (range a).filter (· < b) = range (min a b) from by
    ext; simp [lt_min_iff]] at t
  simpa using t

lemma norm_sum_fee (a p : ℕ) [Fact p.Prime] :
    ∑ i ∈ range a, (normFee p).val ((p:ℤ)^i) = ∑ i ∈ range a, (p:ℝ)⁻¹ ^ i := by
  apply sum_congr rfl
  intro i _
  simp only [normFee,Int.cast_pow,Int.cast_natCast,norm_pow,PadicInt.norm_p]

end CyclicBar.Geo
