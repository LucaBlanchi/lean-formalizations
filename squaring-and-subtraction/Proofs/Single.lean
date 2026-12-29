module

public import Proofs.ShiftDigit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform bound for the cost of a single subtraction. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {x y a V n r k : ℕ} {S T : Set ℕ}


theorem difference_any (h : Bag r S) (hx : Safe V x S) (hy : Safe V y S)
    (hu : 0<x) (hv : 0<y) (ha : a=x+y ∨ a=x*y) (ht : Table 2 1 S)
    (hV : V∈S) (hk : V<2^k) :
    ∃ s≤r+6*k+3,∃ T,S ⊆ T ∧ Bag s T ∧ a-V∈T := by
  by_cases h₁ : V≤x
  · exact ⟨r+3,by omega,difference h hx hy hV h₁ hv ha⟩
  by_cases h₂ : V≤y
  · exact ⟨r+3,by omega,difference h hy hx hV h₂ hu (by rwa [add_comm,mul_comm])⟩
  have he : a-V<2^(k+k) := by
    rw [pow_add]
    rcases ha with e|e
    · have h' := Nat.le_mul_of_pos_right (2^k) (show 0<(2:ℕ)^k by positivity)
      omega
    apply (Nat.sub_le _ _).trans_lt
    rw [e];exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  exact ⟨r+(k+k)*3,by omega,add_binary h ht he⟩

theorem dual_registers {A : ℕ → ℕ} (h : Chain A r) (hk : V<2^k) (hp : 0<V) :
    ∃ s≤(r+1)*(6*k+6),∃ S,Bag s S ∧ Table 2 1 S ∧ V∈S ∧ ∀ j≤r,Safe V (A j) S := by
  induction r with
  | zero =>
    have ht : Table 2 1 (Set.Iic (1+1)) := twoTable (by decide) (by decide) (by decide)
    obtain ⟨S,hs,hS,hV⟩ := add_binary (Bag.small 1) ht hk
    refine ⟨_,by omega,S,hS,ht.sub hs,hV,?_⟩
    intro j hj
    rw [show j=0 by omega,h.1]
    exact ⟨hs (by decide),hs (by decide),hs (show 1-V ≤ 1+1 by omega)⟩
  | succ r ih =>
    obtain ⟨s,hs,S,hS,ht,hV,hA⟩ := ih (h.take (by omega))
    obtain ⟨j,hj,l,hl,ha⟩ := h.2 r (Nat.lt_succ_self _)
    have hu := h.pos (Nat.le_succ_of_le hj)
    have hv := h.pos (Nat.le_succ_of_le hl)
    obtain ⟨U,hu',hU,hm,hn⟩ := one_less hS (hA _ hj) (hA _ hl) hu hv ha
    obtain ⟨t,ht',T,huT,hT,hd⟩ := difference_any hU ((hA _ hj).sub hu') ((hA _ hl).sub hu')
      hu hv ha (ht.sub hu') (hu' hV) hk
    have incl := Set.Subset.trans hu' huT
    refine ⟨t,by rw [Nat.succ_mul];omega,T,hT,ht.sub incl,incl hV,?_⟩
    intro i hi
    by_cases e : i=r+1
    · rw [e];exact ⟨huT hm,huT hn,hd⟩
    exact (hA _ (by omega)).sub incl

theorem single {U : ℕ} (h : V<U) (hp : 0<V) :
    length (U-V) ≤ (length U+1)*(6*Nat.log 2 V+12) := by
  obtain ⟨A,hA,hU⟩ := minimal (hp.trans h)
  obtain ⟨s,hs,S,hS,_,_,hm⟩ := dual_registers hA (Nat.lt_pow_succ_log_self (by decide) V) hp
  have hx := (hm _ le_rfl).2.2
  rw [hU] at hx
  rw [show 6*Nat.log 2 V+12=6*(Nat.log 2 V).succ+6 by omega]
  exact (hS.get hx).trans hs

end AMC.Simulation
