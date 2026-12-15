module

public import Matrices.CubicBinaryNorm
public import Matrices.DivisorBound
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace Matrices.BinaryNorm
open Finset
noncomputable section

theorem fiber_card_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hm : ∀ x ∈ s, f x ∈ t) (k : ℕ)
    (h : ∀ y ∈ t, (s.filter fun x => f x = y).card ≤ k) : s.card ≤ t.card*k := by
  have hh := sum_fiberwise_of_maps_to (s := s) (t := t) (g := f) hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [← hh]
  exact (sum_le_sum h).trans_eq (by simp)

variable {a : ℤ} {N : ℕ}
def classSize (a : ℤ) := (Icc (-(2*a)) (2*a)).card * 2

theorem area_fiber (ha : 1 ≤ a) (hn : 0 < (N:ℤ))
    (s : Finset (ℤ × ℤ)) (hs : ∀ u ∈ s, norm a u = N)
    (hd : ∀ u ∈ s, ∀ w ∈ s, (N:ℤ) ∣ 2*a*det u w) : s.card ≤ classSize a := by
  obtain h|⟨v,hv⟩ := s.eq_empty_or_nonempty
  · simp [h]
  choose k hk using fun u : s => hd u.val u.property v hv
  have hb (u : s) : |k u| ≤ 2*a := by
    apply le_of_mul_le_mul_left _ hn
    rw [← abs_of_pos hn,← abs_mul,← hk u,abs_mul,abs_of_pos hn,abs_of_pos (by linarith : 0 < 2*a),
      mul_comm (N : ℤ)]
    exact mul_le_mul_of_nonneg_left (det_bound ha hn (hs _ u.property) (hs _ hv)) (by linarith)
  let code : s → ↥(Icc (-(2*a)) (2*a)) × Bool :=
    fun u => (⟨k u,mem_Icc.mpr (abs_le.mp (hb u))⟩,decide (0 ≤ dot a u.val v))
  have hi : Function.Injective code := by
    intro u w he
    have hh : k u = k w := congrArg Subtype.val (congrArg Prod.fst he)
    have hdet : det u.val v = det w.val v := mul_left_cancel₀ (by linarith : 2*a ≠ 0)
      ((hk u).trans (by rw [hh];exact (hk w).symm))
    have hsign : 0 ≤ dot a u.val v ↔ 0 ≤ dot a w.val v := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd he
    apply Subtype.ext (norm_injective hn (hs _ hv) hdet ?_)
    have h₁ := norm_identity a u.val v
    have h₂ := norm_identity a w.val v
    rw [hs _ u.property,hdet] at h₁
    rw [hs _ w.property] at h₂
    have heq : dot a u.val v ^ 2 = dot a w.val v ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with heq|heq
    · exact heq
    · omega
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,classSize] using
    Fintype.card_le_of_injective code hi

theorem primitive_count (ha : 1 ≤ a) (hn : 0 < N)
    (s : Finset (ℤ × ℤ)) (hs : ∀ u ∈ s, norm a u = N ∧ IsCoprime u.1 u.2) :
    s.card ≤ N.divisors.card * classSize a := by
  obtain h|⟨v,hv⟩ := s.eq_empty_or_nonempty
  · simp [h]
  apply fiber_card_le s N.divisors (fun u => Int.gcd N (det u v)) _ (classSize a)
  · intro d _
    apply area_fiber ha (by exact_mod_cast hn) _ (fun u hu => (hs u (mem_filter.mp hu).1).1)
    intro u hu w hw
    exact det_dvd (hs _ hv).1 (hs _ hv).2 (hs u (mem_filter.mp hu).1).1 (hs w (mem_filter.mp hw).1).1
      ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
  · intro u _
    exact Nat.mem_divisors.mpr ⟨by exact_mod_cast Int.gcd_dvd_left (N : ℤ) (det u v),hn.ne'⟩

end
end Matrices.BinaryNorm
