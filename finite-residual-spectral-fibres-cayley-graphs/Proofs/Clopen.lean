module
public import Proofs.Response
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
namespace Area
variable {n : ℕ} {r s : Bits}

def active (n : ℕ) (w : P) := m n ∣ i w ∧ ¬m (n+1) ∣ i w

theorem layer_eq {j : ℕ} {w : P} (hn : active n w) (hj : active j w) : n = j := by
  rcases lt_trichotomy n j with h|h|h
  · exact False.elim (hn.2 (dvd_trans (divides h) hj.1))
  · exact h
  exact False.elim (hj.2 (dvd_trans (divides h) hn.1))

theorem active_of_read {w : P} (h : readZ r n (test w) ≠ 0) : active n w := by
  have he : (i w:ZMod (period n)) = m n ∨ (i w:ZMod (period n)) = -(m n) := by
    by_contra! hne
    rw [response,shape_zero,shape_zero,sub_self] at h
    · contradiction
    · exact sub_ne_zero.mpr hne.1.symm
    · change (m n:ZMod (period n)) + (i w : ZMod (period n)) ≠ 0
      rw [add_comm]; exact fun hh => hne.2 (eq_neg_of_add_eq_zero_left hh)
  constructor
  · have hh : m n ∣ (period n:ℤ) := divides (by omega)
    rcases he with e|e
    · exact dvd_sub_self_left.mp (dvd_trans hh ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e))
    rw [← Int.cast_neg] at e
    exact (dvd_sub_right (dvd_neg.mpr (dvd_refl _))).mp
      (dvd_trans hh ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e))
  intro e
  have h0 : (i w : ZMod (period n)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr e
  rw [h0] at he
  rcases he with e|e
  · exact nonzero n e.symm
  exact nonzero n (neg_eq_zero.mp e.symm)

theorem probed (r : Bits) (n : ℕ) (w : P) (hi : i w = m n) (hj : j w = m n * u r (slot n)) :
    readZ r n (test w) = -2 := by
  have hb : bar n w = pt r n := by simp only [bar,hi,hj,pt]
  have hs : (pt r n + pt r n).1 ≠ 0 :=
    fun h => no_sign n (eq_neg_of_add_eq_zero_left h)
  have ht : Nontrivial (ZMod (period n)) := ZMod.nontrivial_iff.mpr (by
    intro e;have h := period_eq n;rw [e] at h;push_cast at h;linarith [big (n+1)])
  rw [response,hb,shape_zero hs,sub_self]
  norm_num [shape,pulse,signal]

theorem other (ne : ¬m n ∣ u r n-u s n) (w : P) (hi : i w = m n)
    (hj : j w = m n * u r (slot n)) : readZ s n (test w) = 0 := by
  have hb : bar n w = pt r n := by simp only [bar,hi,hj,pt]
  have hs : (pt s n + pt r n).1 ≠ 0 :=
    fun h => no_sign n (eq_neg_of_add_eq_zero_left h)
  obtain ⟨k,hk⟩ := coherent r (show n ≤ slot n by unfold slot;omega)
  obtain ⟨l,hl⟩ := coherent s (show n ≤ slot n by unfold slot;omega)
  have hx {i : ℤ} (h1 : -1 ≤ i) (h2 : i ≤ 1) :
      ((pt s n - pt r n).2 : ZMod (period n)) ≠ (i : ZMod (period n)) := by
    intro e
    change ((m n * u s (slot n) : ℤ) : ZMod (period n)) - ((m n * u r (slot n) : ℤ) : ZMod (period n)) = _ at e
    rw [←Int.cast_sub] at e
    obtain ⟨d,hd⟩ := dvd_trans (period_sq n) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e)
    have hv : m n ∣ i := ⟨u s (slot n)-u r (slot n)+m n*d,by linarith⟩
    have h0 := small_eq hv (by linarith [big n]) (by linarith [big n])
    apply ne
    refine ⟨d+l-k, mul_left_cancel₀ (pos n).ne' ?_⟩
    rw [h0] at hd
    linarith only [hd,congrArg (m n * ·) hk,congrArg (m n * ·) hl]
  rw [response,hb,shape_zero hs]
  have h0 := hx (i:=0) (by decide) (by decide)
  have hp := hx (i:=1) (by decide) (by decide)
  have hm := hx (i:= -1) (by decide) (by decide)
  simp only [Int.cast_zero,Int.cast_one,Int.cast_neg] at h0 hp hm
  simp [shape,pulse,signal,show (0:Grid n) ≠ pt s n - pt r n from fun h => h0 (congrArg Prod.snd h.symm),
    show (0,1) ≠ pt s n - pt r n from fun h => hp (congrArg Prod.snd h.symm),
    show (0,-1) ≠ pt s n - pt r n from fun h => hm (congrArg Prod.snd h.symm)]
end Area
end FiniteResidual
