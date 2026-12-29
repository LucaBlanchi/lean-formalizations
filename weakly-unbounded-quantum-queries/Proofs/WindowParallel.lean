module

public import Proofs.WindowCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform parallel lower bound, including the two endpoints. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} (L : Form V) {p : Signal (Addr r s V)}


def correlation (p : Signal (Addr r s V)) :=
  ∑ (a : Fin r → V), ∑ (x : Late s V), ∑ (b : Free r V),
    sign (fn L (sample L a x b))*p (sample L a x b)

theorem pure_parallel (h : 6*s ≤ Fintype.card V) (hp : interfere (Batch _) q p) :
    correlation L p * 2^(2*s) ≤ Fintype.card (Free r V) *
      (2^q*(2*Fintype.card (Late s V))*Real.sqrt (Fintype.card V)^r) := by
  obtain ⟨W,inst,u,v,hu,hv,rfl⟩ := hp
  obtain ⟨P,ep⟩ := factor L hu
  obtain ⟨Q,eq⟩ := factor L hv
  have he (a : Fin r → V) (x : Late s V) :
      ∑ b, sign (fn L (sample L a x b))*inner (u (sample L a x b)) (v (sample L a x b)) =
      (Fintype.card (Free r V):ℝ)*∑ i, tri L (later a) x *
        inner (branch L P a x i) (branch L Q a x (toggle (acc a)+i)) := by
    have H := (masks (Fin r) V).correlation ((L.array (Fin s)).dot (later a x.1) x.2)
      (toggle (acc a)) (branch L P a x) (branch L Q a x)
    simp only [sample_answer,ep,eq,tri]
    simpa only [sign_add] using H
  unfold correlation
  simp only [he,←mul_sum]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ex (a : Fin r → V) :
      ∑ x, ∑ i, tri L (later a) x *
        inner (branch L P a x i) (branch L Q a x (toggle (acc a)+i)) =
      ∑ i, pairSum L P Q a i (toggle (acc a)+i) := sum_comm
  refine le_trans (le_of_eq ?_) (pair_total L P Q h)
  exact congrArg (· * (2:ℝ)^(2*s)) (sum_congr rfl fun a _ => by simpa only [mul_sum] using ex a)

theorem mixed_parallel (h : 6*s ≤ Fintype.card V) (hp : parallel _ q p) :
    correlation L p * 2^(2*s) ≤ Fintype.card (Free r V) *
      (2^q*(2*Fintype.card (Late s V))*Real.sqrt (Fintype.card V)^r) := by
  unfold parallel at hp
  induction hp with
  | pure hp => exact pure_parallel L h hp
  | @average I inst w hw he y _ ih =>
    have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i)
    rw [← sum_mul,he,one_mul] at hh
    refine le_trans (le_of_eq ?_) hh
    simp only [← mul_assoc,← sum_mul]
    congr 1
    unfold correlation
    simp only [mul_sum]
    rw [sum_comm (f:=fun i a => ∑ x : Late s V, ∑ b : Free r V,
      w i*(sign (fn L (sample L a x b))*y i (sample L a x b)))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm (f:=fun i x => ∑ b : Free r V,
      w i*(sign (fn L (sample L a x b))*y i (sample L a x b)))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem parallel_bias (h : 6*s ≤ Fintype.card V) {b : ℝ}
    (hb : feasible (parallel _) (fn (r:=r) (s:=s) L) q b) :
    (Fintype.card V:ℝ)^r*b * 2^(2*s) ≤ 2^q*2*Real.sqrt (Fintype.card V)^r := by
  obtain ⟨_,_,p,hp,e⟩ := hb
  have hh : (∑ _a : Fin r → V, ∑ _x : Late s V, ∑ _c : Free r V, b) ≤ correlation L p :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => e _
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun (α:=Fin r) (β:=V),
    Fintype.card_fin,Nat.cast_pow] at hh
  have H := (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^(2*s))).trans
    (mixed_parallel L h hp)
  apply le_of_mul_le_mul_left _
    (show 0 < (Fintype.card (Free r V):ℝ)*(Fintype.card (Late s V):ℝ) by positivity)
  linarith only [H]

end WeakQueries.Window
