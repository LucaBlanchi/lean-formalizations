module

public import Proofs.FockBound
public import Proofs.Square

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain
noncomputable section

variable {K : Family} {k : ℕ}

def cups (f : ℕ → Co K 3) : (r : ℕ) → Co K (2*r+1)
  | 0 => aug K
  | r+1 => prepend (f r) (cups f r)

theorem prepend_aug (f : Co K 3) : prepend f (aug K) = f := by
  apply lin_ext;intro z
  rw [prepend,sameProduct_basis,aug_basis,mul_one,
    show fstSlots (p:=2) (q:=0) (by omega : 2=2+0) = id by rfl,K.identity]

theorem aug_bounded (K : Family) : bounded (aug K) :=
  ⟨1,by norm_num,fun _ => by rw [aug_basis,abs_one]⟩

theorem cups_bounded {f : ℕ → Co K 3} (b : ∀ i < k, bounded (f i)) : bounded (cups f k) := by
  induction k with
  | zero => rw [cups];exact aug_bounded _
  | succ k ih =>
    rw [cups]
    exact sameProduct_bounded _ (b k (by omega)) (ih fun i hi => b i (by omega))

theorem cups_closed {f : ℕ → Co K 3} (h : ∀ i < k, Closed (f i)) : Closed (cups f k) := by
  induction k with
  | zero => rw [cups];exact aug_closed _
  | succ k ih =>
    rw [cups]
    exact sameProduct_closed _ (h k (by omega)) (ih fun i hi => h i (by omega))

theorem folded_bounded {f : ℕ → Co K 3} (b : ∀ i < k, bounded (f i)) :
    bounded (folded f k) := by
  induction k with
  | zero => rw [folded];exact aug_bounded _
  | succ k ih =>
    rw [folded]
    exact alternating_bounded (sameProduct_bounded _ (alternating_bounded (b k (by omega)))
      (ih fun i hi => b i (by omega)))

theorem folded_eq {f g : ℕ → Co K 3} (h : ∀ i < k, Closed (f i)) (b : ∀ i < k, bounded (f i))
    (e : ∀ i < k, sameClass (g i) (f i)) (bg : ∀ i < k, bounded (g i)) :
    sameClass (folded g k) (cups f k) := by
  induction k with
  | zero => rw [folded,cups];exact sameClass.refl _
  | succ k ih =>
    have H (i : ℕ) (hi : i < k) := h i (by omega)
    have G (i : ℕ) (hi : i < k) := bg i (by omega)
    have Cg (i : ℕ) (hi : i < k+1) := (e i hi).closed (h i hi)
    have C := Cg k (by omega)
    have B := bg k (by omega)
    have U := ((sameClass.alt C B).trans (e k (by omega)))
    have V := ih H (fun i hi => b i (by omega)) (fun i hi => e i (by omega)) G
    have W := folded_closed (fun i hi => Cg i (Nat.lt_succ_of_lt hi) : ∀ i < k, Closed (g i))
    have Z := folded_bounded G
    rw [folded,cups]
    refine (sameClass.alt (sameProduct_closed _ (alt_closed _ C) W)
      (sameProduct_bounded _ (alternating_bounded B) Z)).trans ?_
    cases k with
    | zero => rw [folded,cups,prepend_aug];change sameClass (prepend (alternating (g 0)) (aug K)) _;rw [prepend_aug];exact U
    | succ k => exact prepend_eq U V (h _ (by omega)) W (b _ (by omega)) Z

theorem cups_eq {f g : ℕ → Co K 3} (h : ∀ i < k, Closed (f i)) (b : ∀ i < k, bounded (f i))
    (e : ∀ i < k, sameClass (g i) (f i)) (bg : ∀ i < k, bounded (g i)) :
    sameClass (cups g k) (cups f k) :=
  (folded_eq (fun i hi => (e i hi).closed (h i hi)) bg
    (fun _ _ => sameClass.refl _) bg).symm.trans (folded_eq h b e bg)

theorem alternating_scale {n : ℕ} (a : ℝ) (f : Co K n) :
    alternating (a • f) = a • alternating f := rfl
theorem prepend_scale {n : ℕ} (a b : ℝ) (f : Co K 3) (g : Co K (n+1)) :
    prepend (a • f) (b • g) = (a*b) • prepend f g := by
  apply lin_ext;intro z
  simp only [prepend,sameProduct_basis,LinearMap.smul_apply,smul_eq_mul];ring

theorem folded_scale (f : ℕ → Co K 3) (t : ℕ → ℝ) :
    folded (fun i => t i • f i) k = (∏ i ∈ range k, t i) • folded f k := by
  induction k with
  | zero => simp [folded]
  | succ k ih =>
    rw [folded,folded,ih,alternating_scale,prepend_scale,alternating_scale,prod_range_succ,mul_comm (t k)]

end
end ProductVolume.Singular
