module

public import Proofs.LocalFaces

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

namespace Transport
variable (S : Transport X R t)

theorem first_sum (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (x : X _⦋n+1⦌) (h : d+q ≤ n) :
    S.pair (S.diff d a) b x = (∑ i ∈ range (d+1), (-1:R)^i • S.pair a b (face i x))
      + -((-1:R)^d • S.pair a b x) := by
  change b (back q x) (S.go x 0 (n+1-q) (∑ i ∈ range (d+2),
    (-1:R)^i • S.go (front (d+1) x) (start i) 0 (a (face i (front (d+1) x))))) = _
  rw [sum_range_succ, face_last_front, pow_succ, mul_neg, mul_one, map_add, map_add,
    map_sum, map_sum, show start (d+1) = 0 by simp [start], S.ident, map_smul, map_smul, neg_smul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, map_smul, S.first_pair a b x h i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem last_sum (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (x : X _⦋n+1⦌) (h : d+q ≤ n) :
    (-1:R)^(n-q) • S.pair a (S.dualDiff b) x =
      (∑ i ∈ range (q+1), (-1:R)^(n-q+1+i) • S.pair a b (face (n-q+1+i) x))
      + (-1:R)^(n-q) • S.pair a b x := by
  let v := a (front d x)
  change (-1:R)^(n-q) • S.dualDiff b (back (q+1) x) (S.go x 0 (n+1-(q+1)) v) = _
  have hg := S.go_segment x (q+1) (n+1-(q+1)) 0 1 (by omega) (by omega) (by omega)
  rw [show n+1-(q+1) = n-q by omega] at hg
  rw [show n+1-(q+1) = n-q by omega, dualDiff, sum_range_succ', LinearMap.add_apply,
    LinearMap.sum_apply, smul_add, smul_sum, pow_zero, one_smul,
    face_zero_back x (by omega : q < n+1), LinearMap.comp_apply, show start 0 = 1 by rfl]
  have hgg : S.go (back (q+1) x) 0 1 = S.go x (n-q) (n+1-q) := by
    unfold back
    rw [show n+1-(q+1) = n-q by omega, hg, Nat.add_zero (n-q), show n-q+1 = n+1-q by omega]
  rw [hgg, S.trans]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, S.last_pair a b x h, ← mul_smul,
    ← pow_add, show n-q+(i+1) = n-q+1+i by omega]

/-- Twisted Alexander–Whitney identity. The right input is a cochain in
Hom(L,V). Identity on all simplices, not only on cycles. -/
theorem leibniz (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (x : X _⦋n+1⦌) (h : d+q=n) :
    (∑ i ∈ range (n+2), (-1:R)^i • S.pair a b (face i x)) =
    S.pair (S.diff d a) b x + (-1:R)^d • S.pair a (S.dualDiff b) x := by
  have hr := S.last_sum a b x (le_of_eq h)
  rw [show n-q=d by omega] at hr
  rw [S.first_sum a b x (le_of_eq h), hr, add_add_add_comm, neg_add_cancel, add_zero,
    show n+2=d+1+(q+1) by omega, sum_range_add]

theorem cancel (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (ha : S.diff d a = 0) (hb : ∀ x v, S.dualDiff b x v = 0)
    (x : X _⦋n+1⦌) (k : ℕ) (h : n+1 = d+(2*k+2)+q) :
    (∑ i ∈ range (n+2), (-1:R)^i • S.pair a b (face i x)) = (-1:R)^d • S.pair a b x := by
  let f := fun i => (-1:R)^i • S.pair a b (face i x)
  let v := (-1:R)^d • S.pair a b x
  have h₁ := S.first_sum a b x (by omega)
  rw [ha, show S.pair (0 : X _⦋d+1⦌ → Fin t → R) b x = 0 by simp [pair],
    ← sub_eq_add_neg, eq_comm, sub_eq_zero] at h₁
  have h₂ : (∑ i ∈ range (2*k+1), f (d+1+i)) = -v := by
    calc
      _ = ∑ i ∈ range (2*k+1), ((-1:R)^(d+1) * (-1:R)^i) • S.pair a b x := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        unfold f
        rw [S.middle_pair a b x _ (by omega) (by omega), pow_add]
      _ = _ := by
        rw [← sum_smul, ← mul_sum, alt_sum_odd, pow_succ]
        simp [v]
  have h₃ : (∑ i ∈ range (q+1), f (d+1+(2*k+1)+i)) = v := by
    have hr := S.last_sum a b x (by omega)
    rw [show S.pair a (S.dualDiff b) x = 0 by unfold pair; rw [hb],
      smul_zero, eq_comm, add_eq_zero_iff_eq_neg] at hr
    unfold f v
    rw [show d+1+(2*k+1) = n-q+1 by omega, hr, show n-q = d+(2*k+1) by omega,
      pow_add, Odd.neg_one_pow (show Odd (2*k+1) from ⟨k,rfl⟩)]
    simp
  change ∑ i ∈ range (n+2), f i = v
  change ∑ i ∈ range (d+1), f i = v at h₁
  rw [show n+2=d+1+(2*k+1)+(q+1) by omega, sum_range_add, sum_range_add, h₁, h₂, h₃,
    add_neg_cancel, zero_add]

end Transport

end
end CapVolume
