module

public import Proofs.Tensor

@[expose] public noncomputable section

open Finset
namespace PolyPowers

variable {J : Type} [Fintype J] {D n : ℕ}

def norm (f : J → ℤ → ℤ) (D : ℕ) (j : J) : ℤ := ∑ i : Fin D, (f j i.val)^2

def costs (f : J → ℤ → ℤ) (v : Fin n → ℤ) : ℤ := ∑ j, (∑ i, f j (v i))^2

def mask (f : J → ℤ → ℤ) (D : ℕ) (v : Fin n → ℤ) : ℤ :=
  2 * costs f v - if ∀ i, 0 ≤ v i ∧ v i < D then (n:ℤ)^2 else 0

def asInt (x : Fin n → Fin D) (i : Fin n) : ℤ := (x i).val

lemma mask_inside {f : J → ℤ → ℤ} {v : Fin n → ℤ} (e : mask f D v < 0) :
    ∀ i, 0 ≤ v i ∧ v i < D := by
  by_contra g
  have hc : 0 ≤ costs f v := sum_nonneg fun _ _ => sq_nonneg _
  rw [mask,ite_eq_right g] at e
  linarith

lemma negative {f : J → ℤ → ℤ} {w : Fin D → ℤ}
    (nn : ∀ i, 0 ≤ w i) (hp : 0 < total w)
    (test : ∀ j, avg w (fun i => f j i.val) = 0)
    (large : 2 * ∑ j, norm f D j < n) :
    avg (product n w) (fun x => mask f D (asInt x)) < 0 := by
  let W := product n w
  have up : avg W (fun x => costs f (asInt x)) ≤ (n:ℤ)*total W * ∑ j, norm f D j := by
    unfold costs
    rw [avg.sum W (fun j x => (∑ i, f j (asInt x i))^2),mul_sum]
    apply sum_le_sum
    intro j _
    apply avg.bound nn (test j)
    exact fun i => single_le_sum (f := fun i : Fin D => (f j i.val)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  have nnM : 0 ≤ ∑ j, norm f D j := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 < (n:ℤ) := by linarith
  have wpos : 0 < total W := total_pos hp
  have cap (x : Fin n → Fin D) : ∀ i, 0 ≤ asInt x i ∧ asInt x i < D :=
    fun i => ⟨by unfold asInt; omega, by unfold asInt; exact_mod_cast (x i).isLt⟩
  have eq (x : Fin n → Fin D) : mask f D (asInt x) = 2 * costs f (asInt x) - (n:ℤ)^2 := by
    rw [mask,ite_eq_left (cap x)]
  simp only [eq]
  rw [avg.sub W (fun x => 2 * costs f (asInt x)) (fun _ => (n:ℤ)^2),avg.smul,avg.const]
  linarith [mul_lt_mul_of_pos_left large (mul_pos hn wpos)]

lemma positive {f : J → ℤ → ℤ} {w : Fin D → ℤ}
    (nn : ∀ i, 0 ≤ w i) (j : J)
    (test : ∀ r : ℤ, total w ≤ avg w (fun i => f j (i.val+r))) (r : Fin n → ℤ) :
    0 ≤ avg (product n w) (fun x => mask f D (asInt x + r)) := by
  let W := product n w
  let t (x : Fin n → Fin D) := (∑ i, f j ((x i).val + r i))^2
  have lo : total W * (n:ℤ)^2 ≤ avg W t :=
    avg.large nn (fun i z => f j (z.val+r i)) (fun i => test (r i))
  have point (x) : t x - (n:ℤ)^2 ≤ mask f D (asInt x + r) := by
    have e : t x ≤ costs f (asInt x + r) :=
      single_le_sum (f := fun k => (∑ i, f k ((asInt x + r) i))^2)
        (fun _ _ => sq_nonneg _) (mem_univ j)
    have h : 0 ≤ t x := sq_nonneg _
    unfold mask
    split <;> linarith [sq_nonneg (n:ℤ)]
  have l := avg.mono (show ∀ x, 0 ≤ W x from product_nonneg nn) point
  rw [avg.sub W t (fun _ => (n:ℤ)^2),avg.const] at l
  exact (sub_nonneg.mpr lo).trans l

lemma amplified {u : Fin D → ℤ} {w : J → Fin D → ℤ}
    (nn : ∀ i, 0 ≤ u i) (hp : 0 < total u) (nnw : ∀ j i, 0 ≤ w j i)
    (sep : ∀ j, ∃ t : ℤ → ℤ, avg u (fun i => t i.val) = 0 ∧
      ∀ r : ℤ, total (w j) ≤ avg (w j) (fun i => t (i.val+r))) :
    ∃ (n : ℕ) (F : (Fin n → ℤ) → ℤ), 0 < n ∧
      (∀ v, F v < 0 → ∀ i, 0 ≤ v i ∧ v i < D) ∧
      avg (product n u) (fun x => F (asInt x)) < 0 ∧
      ∀ j r, 0 ≤ avg (product n (w j)) (fun x => F (asInt x + r)) := by
  choose f test good using sep
  let n := (2 * ∑ j, norm f D j).toNat + 1
  exact ⟨n,mask f D,by unfold n; omega,fun _ e => mask_inside e,
    negative nn hp test (by unfold n; omega),fun j => positive (nnw j) j (good j)⟩

end PolyPowers
