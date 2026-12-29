module
public import Proofs.ResidueClass
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
open Box
variable {k N : ℕ} {L : Pattern (Fin k)}
open Real
variable {B : Set ℕ} [DecidablePred (· ∈ B)] {d b : ℕ}


omit [DecidablePred (· ∈ B)] in
theorem lift_steps (x : ℕ → ℕ) (u : x 0 ≠ x 1)
    (e : ∀ i, i+1 < k → x (i+1) + x 0 = x i + x 1)
    (p : 0 < W) (h : ∀ i, i < k → W*x i+b ∈ B) :
    ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  rcases u.lt_or_gt with t|t
  · have eq (n) (hn : n < k) : x n = x 0 + n*(x 1-x 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul]
        have := ih (by omega)
        have := e n hn
        omega
    refine ⟨W*x 0+b,W*(x 1-x 0),Nat.mul_pos p (Nat.sub_pos_of_lt t),?_⟩
    intro i hi
    have g := h i hi
    rw [eq i hi] at g
    convert g using 1
    ring
  have eq (n) (hn : n < k) : x (k-1-n) = x (k-1) + n*(x 0-x 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul]
      have := ih (by omega)
      have q := e (k-1-(n+1)) (by omega)
      rw [show k-1-(n+1)+1 = k-1-n by omega] at q
      omega
  refine ⟨W*x (k-1)+b,W*(x 0-x 1),Nat.mul_pos p (Nat.sub_pos_of_lt t),?_⟩
  intro i hi
  have g := h (k-1-i) (by omega)
  rw [eq i hi] at g
  convert g using 1
  ring

omit [DecidablePred (· ∈ B)] in
theorem lift_zmod [NeZero N] {a s : ZMod N} (t : s ≠ 0) (p : 0 < W)
    (u : ∀ i : Fin k, 2*(a+coeffs N k i*s).val < N ∧ W*(a+coeffs N k i*s).val+b ∈ B) :
    ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  let x (i : ℕ) := (a+(i:ZMod N)*s).val
  have h (i) (hi : i < k) : 2*x i < N ∧ W*x i+b ∈ B := by
    exact u ⟨i,hi⟩
  apply lift_steps x _ _ p (fun i hi => (h i hi).2)
  · intro l
    have e := ZMod.val_injective N l
    simp [t] at e
  intro i hi
  have g (j) (l : j < k) := (h j l).1
  have r : x (i+1)+x 0 < N := by have := g (i+1) hi; have := g 0 (by omega); omega
  have q : x i+x 1 < N := by have := g i (by omega); have := g 1 (by omega); omega
  have e : ((x (i+1)+x 0:ℕ):ZMod N) = ((x i+x 1:ℕ):ZMod N) := by
    simp only [x,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one,Nat.cast_zero]; ring
  exact (ZMod.val_natCast_of_lt r).symm.trans ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt q))

theorem lift_progression [NeZero N] {a s : ZMod N} (t : s ≠ 0)
    (u : ∀ i : Fin k, 0 < sampleWeight B R w b N (a+coeffs N k i*s)) :
    ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  apply lift_zmod (k:=k) (b:=b) t (primorial_pos w)
  intro i
  have r := u i
  unfold sampleWeight at r
  split at r
  next l => exact ⟨(mem_filter.mp l).2.1,(mem_filter.mp l).2.2.2⟩
  exact False.elim (lt_irrefl _ r)

theorem primes (h : ∀ n ∈ B, Nat.Prime n)
    (b : 0 < limsup (fun y : ℕ => (count B y:ℝ) / y.primeCounting) atTop)
    (k : ℕ) :
    ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  let j := k+2
  have e : 2 ≤ j := by unfold j; omega
  have d := power_gt j
  obtain ⟨c,hc,v⟩ := band_large (by omega : 2 < power j) b
  obtain ⟨w,hw⟩ := (sieve_ap e (by positivity : 0 < c/4)).exists
  obtain ⟨R,f,g,l⟩ := (v.and_eventually (hw.and (eventually_ge_atTop (primorial w)))).exists
  have t := primorial_pos w
  have u := t.trans_le l
  obtain ⟨b',p⟩ := pigeon h t l (power j)
  let N := size (primorial w) R (power j)
  have bd := sample_bounds (N:=N) h u w b'
  obtain ⟨a,s,hs,kp⟩ := g N (size_bounds t l (by omega)).1 b' _
    (fun x => (bd x).1) (fun x => (bd x).2.1) (fun x => (bd x).2.2) (sample_mass l (by omega) hc f p)
  obtain ⟨a',s',q,ap⟩ := lift_progression hs kp
  exact ⟨a',s',q,fun i hi => ap i (by unfold j; omega)⟩

end SimplexRemoval.Sieve
