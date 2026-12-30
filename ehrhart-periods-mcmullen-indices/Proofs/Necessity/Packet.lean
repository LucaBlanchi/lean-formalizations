module
public import Proofs.Necessity.Clamp

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

def packet (V : J → ι → ℝ) (m : J) (s : Finset J) (E : J → ℕ) (D r : ℕ) : Set (J → ℝ) :=
  {w | ∃ l : ℤ, w ∈ W V m s E s (l * D + r)}

def fibre (V : J → ι → ℝ) (m : J) (s : Finset J) (E : J → ℕ) (D r k : ℕ) :=
  W V m s E s ((k:ℤ)*D+r)

omit [Fintype ι] [LinearOrder J] in
theorem packet_union (hr : r < D) (hk : ∑ i,E i ≤ k) :
    packet V m s E D r = ⋃ l : Fin (k+1), fibre V m s E D r l := by
  ext w
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨l,hl⟩
    have hn := nonneg hl
    have hu := bound hl
    have lo : 0 ≤ l := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right (show l ≤ -1 by omega) (Int.natCast_nonneg D)
      omega
    have hi : l ≤ k := by
      have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ D by omega) lo
      omega
    exact ⟨⟨l.toNat,by omega⟩,by simpa [fibre,Int.toNat_of_nonneg lo] using hl⟩
  rintro ⟨l,hl⟩
  exact ⟨l,hl⟩

theorem packet_fin (hg : Good V s) (hr : r < D) : (packet V m s E D r).Finite := by
  rw [packet_union hr le_rfl]
  exact Set.finite_iUnion fun _ => finite hg

theorem packet_card (hg : Good V s) (hr : r < D) (hk : ∑ i,E i ≤ k) :
    ((packet V m s E D r).ncard:ℚ) =
      ∑ l ∈ range (k+1), size V m s E s ((l:ℤ)*D+r) := by
  have hd : Pairwise fun i j : Fin (k+1) =>
      Disjoint (fibre V m s E D r i) (fibre V m s E D r j) := by
    intro i j h
    rw [Set.disjoint_left]
    intro w hi hj
    have he : (i.val:ℤ)*D+r = (j.val:ℤ)*D+r := by exact_mod_cast hi.2.1.symm.trans hj.2.1
    have hn : (D:ℤ) ≠ 0 := by omega
    exact h (Fin.ext (by exact_mod_cast mul_right_cancel₀ hn (add_right_cancel he)))
  rw [packet_union hr hk]
  unfold fibre at hd ⊢
  rw [Set.ncard_iUnion_of_finite (fun _ => finite hg) hd,
    finsum_eq_sum_of_fintype,Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  rfl

omit [Fintype ι] [LinearOrder J] in
theorem no_neg (hn : n < 0) : diff D k (size V m s E A) n = 0 := by
  induction k generalizing n with
  | zero =>
    have : W V m s E A n = ∅ := Set.eq_empty_of_forall_notMem fun _ hw => hn.not_ge (nonneg hw)
    simp [size,this]
  | succ k ih => rw [step,ih hn,ih (by omega),sub_zero]

theorem evaluate (hg : Good V s) (hr : r < D) (hk : ∑ i,E i ≤ k)
    (last : diff D (d+1) (size V m s E A) = size V m s E s) :
    diff D d (size V m s E A) ((k:ℤ)*D+r) = (packet V m s E D r).ncard := by
  rw [packet_card hg hr hk,← last]
  clear hk
  induction k with
  | zero =>
    rw [sum_range_one,step,no_neg (n:=(↑(0:ℕ):ℤ)*D+r-D) (by simp;omega),sub_zero]
  | succ k ih =>
    rw [sum_range_succ,← ih,step,show ((k+1:ℕ):ℤ)*D+r-D = (k:ℤ)*D+r by push_cast;ring]
    ring

end EhrhartCaps.Nec
