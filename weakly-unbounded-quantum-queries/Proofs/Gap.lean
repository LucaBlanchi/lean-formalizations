module

public import Proofs.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Correlation and bias of any one-batch algorithm on the free-table function. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Form
open Finset
open scoped Classical

variable {V A : Type} [AddCommGroup V] [Fintype V] {q m : ℕ} (L : Form V)
  (e : Tables m × V ↪ A) {p : Signal A} {b : ℝ}

def correlationSum (p : Signal A) :=
  ∑ l, ∑ x, sign (L.freeFn e (L.freeInput e l x))*p (L.freeInput e l x)

theorem pure_bound (h : interfere (Batch A) q p) :
    L.correlationSum e p ≤ Fintype.card (Mask (Blocks m) V)*schur (Blocks m) V q := by
  obtain ⟨W,inst,u,v,hu,hv,rfl⟩ := h
  obtain ⟨a,U,ha,hs,hu,eu⟩ := L.compress e hu
  obtain ⟨b,B,hb,ht,hv,ev⟩ := L.compress e hv
  have hh (l) :
      ∑ x, sign (L.freeFn e (L.freeInput e l x))*inner (u (L.freeInput e l x)) (v (L.freeInput e l x)) ≤
      (Fintype.card (Mask (Blocks m) V):ℝ)*∑ s, a s*b (toggle (prefixes l)+s) := by
    simp only [L.free_restricted,eu,ev]
    simpa only [hu,hv] using
      (masks (Blocks m) V).correlation_le (L.cross l) (toggle (prefixes l)) (U l) (B l)
  have he := (Equiv.ofBijective (prefixes (V:=V) (m:=m))
    prefixes_injective.bijective_of_finite).sum_comp (fun z => ∑ s, a s*b (toggle z+s))
  refine le_trans (sum_le_sum (s:=univ) fun l _ => hh l) ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact he.le.trans (toggle_sum ha hb hs ht)

theorem mixed_bound (h : parallel A q p) :
    L.correlationSum e p ≤ Fintype.card (Mask (Blocks m) V)*schur (Blocks m) V q := by
  unfold parallel at h
  induction h with
  | pure h => exact L.pure_bound e h
  | average w hw he y _ ih =>
    have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i)
    rw [← sum_mul,he,one_mul] at hh
    refine le_trans (le_of_eq ?_) hh
    unfold correlationSum
    simp only [mul_sum]
    rw [sum_comm (f:=fun i l => ∑ x, w i*(sign (L.freeFn e (L.freeInput e l x))*y i (L.freeInput e l x)))]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem batch_bias (h : feasible (parallel A) (L.freeFn e) q b) :
    Fintype.card (Blocks m → V)*b ≤ schur (Blocks m) V q := by
  obtain ⟨_,_,p,hp,h⟩ := h
  have hh : (∑ _l : Blocks m → V, ∑ _x : Mask (Blocks m) V, b) ≤ L.correlationSum e p :=
    sum_le_sum fun l _ => sum_le_sum fun x _ => h (L.freeInput e l x)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  rw [mul_left_comm] at hh
  exact le_of_mul_le_mul_left (le_trans hh (L.mixed_bound e hp)) (by positivity)

end WeakQueries.Form
