module

public import Proofs.DoubleNormal
public import Proofs.Sandwich

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open FreeGroup List

structure Boundary {α : Type} (q : FreeGroup α) where
  word : Bool → List (α × Bool)
  first : Bool → α × Bool
  start (i : Bool) : (word i).head? = some (first i)
  diff (i : Bool) : (first i).1 ≠ (first (!i)).1
  nodup (i : Bool) : (word i).Nodup
  cyclic (i : Bool) : IsCyclicallyReduced (word i)
  value (i : Bool) : mk (word i) = if i then q⁻¹ else q

variable {α : Type} {q : FreeGroup α} (d : Boundary q)

def branch (n : ℕ) (i : Bool) : FreeGroup α →* FreeGroup α :=
  (MulAut.conj (mk (d.word i) ^ n)).toMonoidHom

lemma fixes (n : ℕ) (i : Bool) : branch d n i q = q := by
  change mk (d.word i) ^ n * q * (mk (d.word i) ^ n)⁻¹ = q
  rw [d.value]
  cases i
  · rw [ite_eq_right Bool.false_ne_true,(Commute.refl q).pow_left n |>.eq,mul_inv_cancel_right]
  · rw [ite_eq_left rfl,(Commute.refl q).inv_left.pow_left n |>.eq,mul_inv_cancel_right]

def fold (n : ℕ) : Joined q →* FreeGroup α :=
  glue q (branch d n) ((fixes d n _).trans (fixes d n _).symm)

@[simp] lemma fold_side (n : ℕ) (i : Bool) (x : FreeGroup α) :
    fold d n (side q i x) = MulAut.conj (mk (d.word i) ^ n) x :=
  glue_side _ _ _ _ _

lemma fold_onto (n : ℕ) : Function.Surjective (fold d n) := by
  intro x
  exact ⟨side q false ((MulAut.conj (mk (d.word false) ^ n)).symm x),
    by rw [fold_side,MulEquiv.apply_symm_apply]⟩

lemma fold_letters (i : Bool) (x : FreeGroup α) (hx : x ∉ Subgroup.zpowers q)
    {n : ℕ} (h : x.toWord.length < n) :
    let w := (fold d n (side q i x)).toWord
    w.head? = some (d.first i) ∧ (invRev w).head? = some (d.first i) := by
  dsimp only
  rw [fold_side,MulAut.conj_apply]
  apply ends (d.nodup i) (d.cyclic i) (d.start i) x _ h
  rw [d.value]
  cases i <;> simpa using hx

lemma chain_letter {i : Bool} {z : Joined q} (hz : Chain q i z) :
    ∃ k : ℕ, ∀ n > k, (fold d n z).toWord.head? = some (d.first i) := by
  induction hz with
  | start i x hx => exact ⟨_,fun _ hn => (fold_letters d i x hx hn).1⟩
  | @more i x hx y _ ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨max k x.toWord.length,fun n hn => ?_⟩
    obtain ⟨he,hf⟩ := fold_letters d i x hx (lt_of_le_of_lt (le_max_right _ _) hn)
    have hg := hk n (lt_of_le_of_lt (le_max_left _ _) hn)
    have hr : IsReduced ((fold d n (side q i x)).toWord ++ (fold d n y).toWord) := by
      apply IsChain.append isReduced_toWord isReduced_toWord
      rw [mirror_head.mp hf,hg]
      simp [d.diff]
    rw [_root_.map_mul,toWord_mul,hr.reduce_eq,head?_append,he]
    rfl

theorem separates (z : Joined q) (hz : z ≠ 1) : ∃ n, fold d n z ≠ 1 := by
  rcases normal z with ⟨x,_,rfl⟩|⟨i,hi⟩
  · refine ⟨0,fun h => hz ?_⟩
    simp only [fold_side,pow_zero,_root_.map_one,MulAut.one_apply] at h
    rw [h,_root_.map_one]
  obtain ⟨k,hk⟩ := chain_letter d hi
  refine ⟨k+1,fun h => ?_⟩
  have hh := hk (k+1) (by omega)
  rw [h,toWord_one] at hh
  cases hh

end ProfiniteFibres.Surface
