module

public import Proofs.Progression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer-valued arguments of rational polynomials. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {P : ℚ[X]} {r b D : ℕ} {F : ℤ[X]}

def Forward (P : ℚ[X]) : Prop :=
  ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → P.eval (n:ℚ) = m → length m ≤ length n+K

def Backward (P : ℚ[X]) : Prop :=
  ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → P.eval (n:ℚ) = m → length n ≤ length m+K

lemma reach_increment {n k : ℕ} (h : Reaches n k) (t : ℕ) : Reaches (n+t) (k+t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

lemma clear_shift (h : 0 < D) (g : Growth F)
    (eq : ratPoly F = C (D:ℚ)*P) (fwd : Forward P)
    (j : ℕ → ℕ) (bounded : ∀ t, j t ≤ r)
    (int : ∀ t, (D:ℤ) ∣ F.eval ((tower t+j t:ℕ):ℤ)) :
    ∃ U : ℤ[X], P = ratPoly U := by
  let V (m : ℕ) := F.comp (X+C (m:ℤ))
  let A (t : ℕ) := V (j t)
  let W := (range (r+1)).sup (fun x => weight (V x))
  have small (t : ℕ) : weight (A t) ≤ W := le_sup (f:=fun x => weight (V x))
    (mem_range.mpr (show j t < r+1 by have := bounded t;omega))
  have deg (t : ℕ) : (A t).natDegree = F.natDegree := by unfold A V;rw [natDegree_comp,natDegree_X_add_C,mul_one]
  have lead (t : ℕ) : (A t).leadingCoeff = F.leadingCoeff.toNat := by
    unfold A V
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C];decide),leadingCoeff_X_add_C,one_pow,mul_one,
      Int.toNat_of_nonneg g.2.le]
  obtain ⟨K,hK⟩ := fwd
  have grow : Tendsto (fun t => tower t + j t) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tower_strict.tendsto_atTop
  have ok : ∀ᶠ t : ℕ in atTop, ∃ x : ℕ, input (A t) t = D*x ∧ length x ≤ t+(K+r+1) := by
    filter_upwards [grow.eventually hK,grow.eventually (grow_input g.1 g.2 0)] with t bound pos
    obtain ⟨z,ez⟩ := int t
    rw [ez] at pos
    have zp : 0 < z := pos_of_mul_pos_right pos (by positivity)
    have zq : P.eval ((tower t+j t:ℕ):ℚ) = z.toNat := by
      have hh := rat_eval F (tower t+j t)
      rw [eq,eval_mul,eval_C,ez,Int.cast_mul,Int.cast_natCast] at hh
      rw [←Int.cast_natCast z.toNat,Int.toNat_of_nonneg zp.le]
      exact mul_left_cancel₀ (by positivity : (D:ℚ) ≠ 0) hh
    refine ⟨z.toNat,?_,?_⟩
    · rw [input,show A t = F.comp (X+C (j t:ℤ)) from rfl,eval_comp,eval_add,eval_X,eval_C,
        ←Nat.cast_add,ez,←Int.toNat_of_nonneg zp.le,←Nat.cast_mul,Int.toNat_natCast,Int.toNat_natCast]
    have := bound z.toNat (by omega) zq
    have := (reach_increment (tower_reaches t) (j t)).le
    have := bounded t
    omega
  obtain ⟨t,_,_,dvd⟩ := recover_denominator h g.1 (by have := g.2;omega) A deg lead small _ 0 ok
  obtain ⟨U,hu⟩ := dvd
  have de := congrArg (fun Q : ℤ[X] => Q.comp (X-C (j t:ℤ))) hu
  simp only [A,V,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,C_mul_comp] at de
  exact to_integer h eq ⟨_,de⟩

lemma forward_necessity (d : 0 < P.natDegree) (l : 0 < P.leadingCoeff)
    (hr : P.eval (r:ℚ) = b) (fwd : Forward P) : ∃ U : ℤ[X], Pos U ∧ P = ratPoly U := by
  obtain ⟨D,h,F,eq⟩ := common_denom P
  obtain ⟨H,_,_,comp,_⟩ := progression d l hr h eq
  choose j bd s hs using progresses h r
  have int (t : ℕ) : (D:ℤ) ∣ F.eval ((tower t+j t:ℕ):ℤ) := by
    have e := congrArg (fun Z : ℤ[X] => Z.eval (s t:ℤ)) comp
    simp only [eval_comp,line,eval_add,eval_mul,eval_C,eval_X] at e
    rw [hs,Nat.cast_add,Nat.cast_mul]
    exact ⟨_,e⟩
  obtain ⟨U,hu⟩ := clear_shift h (denom_growth d l h eq).1 eq fwd j bd int
  have g : Growth U := by
    have hx : ratPoly U = C ((1:ℕ):ℚ)*P := by simp [hu]
    exact (denom_growth d l (by decide) hx).1
  refine ⟨U,?_,hu⟩
  obtain ⟨K,hK⟩ := fwd
  apply ordinary_pump g.1 g.2 (K+1)
  filter_upwards [tower_strict.tendsto_atTop.eventually hK,
    tower_strict.tendsto_atTop.eventually (grow_input g.1 g.2 0)] with t h₁ h₂
  have eq' : P.eval (tower t:ℚ) = input U t := by
    rw [hu,rat_eval,input,←Int.cast_natCast (U.eval (tower t:ℤ)).toNat,Int.toNat_of_nonneg (by omega)]
  have := h₁ _ (by unfold input;omega) eq'
  have := (tower_reaches t).le
  omega

end PolyPowers
