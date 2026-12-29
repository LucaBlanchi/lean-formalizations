module

public import Proofs.WindowBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Theorem 3 in finite form. Free tables precede the remaining linear pairs. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset Real
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


def indexed (d r s : ℕ) (x : Cube (Addr r s (Cube (Fin d)))) : Bit :=
  if h : ∃ a : Lab r s → Cube (Fin d), ∀ i y, x (addr i y) = ∑ j, a i j * y j
  then evaluate x (pref (h.choose ∘ Sum.inl)) else 1

theorem interpolate {d : ℕ} (hd : 10 ≤ d) (hk : r+s=d^2) :
    let f := indexed d r s
    let k := (d:ℝ)^2
    k*d ≤ cost (classical _) f ∧ cost (classical _) f ≤ k*d+2*k+8*d ∧
    k-1 ≤ cost (adaptive _) f ∧ cost (adaptive _) f ≤ k+9*d ∧
    2*s+r*(d:ℝ)/2-1 ≤ cost (parallel _) f ∧ cost (parallel _) f ≤ 2*k+r*(d:ℝ)/2+8*d := by
  let L := dots (Fin d)
  have he : indexed d r s = fn (r:=r) (s:=s) L := by
    funext x
    unfold fn indexed
    split_ifs with h h' h'
    · rfl
    · exact False.elim (h' h)
    · exact False.elim (h h')
    rfl
  have hn : 3 ≤ r+s := by nlinarith
  have : Nonempty (Lab r s) := Fintype.card_pos_iff.mp
    (by simp only [Lab,Seq,Fintype.card_sum,Fintype.card_fin];omega)
  have hη := (probability_range (I:=Lab r s) (V:=Cube (Fin d))).1
  have hz := lab_penalty hd hk
  have hh : (r:ℝ)+s=(d:ℝ)^2 := by exact_mod_cast hk
  have ht : 6*(r+s) ≤ 2^d := hk.symm ▸ enough hd
  obtain ⟨c,a,p⟩ := upper L hn
  rw [he]
  refine ⟨?_, c.upper.trans ?_, ?_,a.upper.trans ?_,parallel_lower (by omega),p.upper.trans ?_⟩
  · have hl := (restriction L r s).lower
    rw [Fintype.card_fun,vector_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      logb_pow,log_two_pow,show Fintype.card (Seq r s)=d^2 by simp [Seq,hk],Nat.cast_pow] at hl
    exact hl
  · rw [pay hη (by positivity),Fintype.card_fun,vector_card,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat,logb_pow,log_two_pow,show Fintype.card (Seq r s)=d^2 by simp [Seq,hk]]
    push_cast
    linarith
  · rw [←hh]
    exact adaptive_lower L (by rw [vector_card];exact ht)
  · rw [pay hη (by positivity),log_root (by positivity),vector_card,Nat.cast_pow,
      Nat.cast_ofNat,log_two_pow]
    push_cast
    linarith
  · rw [pay hη (by positivity),log_root (by positivity),Fintype.card_fun,
      Fintype.card_fin,vector_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,logb_pow,log_two_pow]
    push_cast
    linarith

end WeakQueries.Window
