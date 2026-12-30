module
public import Proofs.Necessity.Compare

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

def strip (V : J → ι → ℝ) (m : J) (s : Finset J) (h D d : ℕ) :=
  diff D d (diff h 1 (size V m s (ht m h D) ∅))

theorem along {D r : ℕ} (hD : 0 < D) : Tendsto (fun k : ℕ => (k:ℤ)*D+r) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b.toNat] with k hk
  have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ D by omega) (Int.natCast_nonneg k)
  omega

theorem strip_packet (hg : Good V s) (hm : m ∈ s) (hr : r < D)
    (gm : Grid ((h:ℝ) • V m)) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i)) (hs : s.card = d+2)
    (hk : ∑ i,ht m h D i ≤ k) :
    strip V m s h D d ((k:ℤ)*D+r) = (Pac V m s h D r).ncard := by
  have grid (i) : Grid ((ht m h D i:ℝ) • V i) := by
    by_cases e : i = m
    · simpa [e,ht] using gm
    simpa [e,ht] using he i e
  have a := clamp (m:=m) (A:=∅) hg grid (singleton_subset_iff.mpr hm) (by simp)
    (D:=h) (by simp [ht])
  rw [card_singleton,union_empty] at a
  have b := clamp (m:=m) (A:={m}) hg grid (erase_subset m s) (by simp)
    (D:=D) (fun i hi => ite_eq_right (mem_erase.mp hi).1)
  rw [card_erase_of_mem hm,hs,show d+2-1=d+1 by omega,
    show s.erase m ∪ {m} = s by simp [hm]] at b
  rw [strip,a]
  exact evaluate hg hr hk b

theorem strip_cmp (hg : Good V s) (hm : m ∈ s) (hh : 0 < h) (hd : h < D)
    (gm : Grid ((h:ℝ) • V m)) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i)) (hs : s.card ≤ d+2) :
    ∀ᶠ k : ℕ in atTop,
      strip V m s h D d ((k:ℤ)*D+h) ≤ strip V m s h D d ((k:ℤ)*D) ∧
      (s.card = d+2 → strip V m s h D d ((k:ℤ)*D+h) = strip V m s h D d ((k:ℤ)*D) →
        ∃ w ∈ Pac V m s h D h, w m = 0) := by
  rcases hs.eq_or_lt with e|lt
  · filter_upwards [eventually_ge_atTop (∑ i,ht m h D i)] with k hk
    have r := strip_packet hg hm (hh.trans hd) gm he e hk
    rw [Nat.cast_zero,add_zero] at r
    rw [r,strip_packet hg hm hd gm he e hk]
    obtain ⟨le,t⟩ := Nec.compare hg hm hh hd gm he
    exact ⟨by exact_mod_cast le,fun _ he => t (by exact_mod_cast he)⟩
  have grid (i) : Grid ((ht m h D i:ℝ) • V i) := by
    by_cases e : i = m
    · simpa [e,ht] using gm
    simpa [e,ht] using he i e
  have emp : Ends (strip V m s h D d) := by
    apply clamps_end hg grid (T:=s.erase m) (U:={m})
    · simp [hm]
    · simp
    · exact fun i hi => ite_eq_right (mem_erase.mp hi).1
    · simp [ht]
    · rw [card_erase_of_mem hm];omega
    · simp
  filter_upwards [(along (r:=h) (hh.trans hd)).eventually emp,
    (along (r:=0) (hh.trans hd)).eventually emp] with k a b
  rw [Nat.cast_zero,add_zero] at b
  exact ⟨a.trans_le b.ge,fun e => (lt.ne e).elim⟩

end EhrhartCaps.Nec
