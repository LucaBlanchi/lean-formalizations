module

public import Proofs.Average
public import Mathlib.Data.Nat.Choose.Central

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street Multiplicative

variable {ι J H K : Type} [Group H] [Group K]

def ret (t : Trial ι) (b : ι → H) (n : ℕ) (x : H) :=
  (t.runs n).avg (fun w => if x*val b w = 1 then (1:ℝ) else 0)

lemma ret_nonneg (t : Trial ι) (b : ι → H) (n x) : 0 ≤ ret t b n x :=
  (t.runs_length n).lower fun _ _ => by split <;> norm_num

@[simp] lemma ret_zero (t : Trial ι) (b : ι → H) (x) :
    ret t b 0 x = if x = 1 then 1 else 0 := by simp [ret]

lemma ret_succ (t : Trial ι) (b : ι → H) (n x) :
    ret t b (n+1) x = t.avg (fun i => ret t b n (x*b i)) := by
  simp only [ret,Trial.runs_succ,val_cons,mul_assoc]
  rfl

variable [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]

def both (b : ι → H) (c : J → K) (p : ι × J) := (b p.1,c p.2)

lemma ret_both (b : ι → H) (c : J → K) (n x y) :
    ret (Trial.uniform _) (both b c) n (x,y) =
      ret (Trial.uniform _) b n x * ret (Trial.uniform _) c n y := by
  induction n generalizing x y with
  | zero =>
    simp [Prod.mk_eq_one]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [ret_succ,ret_succ,ret_succ,avg_pair]
    simp only [both,Prod.mk_mul_mk,ih,Trial.avg_mul,Trial.avg_mul']

def sign (a : Bool) : Multiplicative ℤ := ofAdd (if a then 1 else -1)
def wins : List Bool → ℕ
  | [] => 0
  | false::u => wins u
  | true::u => wins u + 1

lemma displacement (u : List Bool) :
    toAdd (val sign u) = (2:ℤ)*wins u - u.length := by
  induction u with
  | nil => simp [wins]
  | cons a u ih => cases a <;> simp [wins,sign,ih] <;> omega

lemma probability (n j : ℕ) :
    (words Bool n).avg (fun u => if wins u = j then (1:ℝ) else 0) = (n.choose j:ℝ)/2^n := by
  unfold words
  induction n generalizing j with
  | zero =>
    cases j <;> simp [wins]
  | succ n ih =>
    rw [Trial.runs_succ,Trial.avg_uniform,Fintype.sum_bool]
    cases j with
    | zero =>
      simp only [wins,Nat.succ_ne_zero,ite_false,Trial.avg_const,Nat.choose_zero_right,
        Fintype.card_bool,Nat.cast_ofNat,Nat.cast_one,pow_succ]
      erw [ih 0,Nat.choose_zero_right,Nat.cast_one]
      ring
    | succ j =>
      simp only [wins,Nat.succ.injEq,ih,Nat.choose_succ_succ,Fintype.card_bool,Nat.cast_add,
        Nat.cast_ofNat,pow_succ]
      erw [ih j.succ]
      ring

lemma central_bound (j : ℕ) :
    (2*(j:ℝ)+1)*(j.centralBinom:ℝ)^2 ≤ (2^(2*j):ℝ)^2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have e : ((j:ℝ)+1)*(j+1).centralBinom = 2*(2*j+1)*(j.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    rw [Nat.cast_succ,Nat.mul_succ,pow_add]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((j:ℝ)+1)^2 by positivity)
    calc
      _ = (2*((j:ℝ)+1)+1) * (((j:ℝ)+1)*(j+1).centralBinom)^2 := by ring
      _ ≤ ((j:ℝ)+1)^2 * (2^(2*j) * 2^2 : ℝ)^2 := by
        rw [e]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (show (2*(j:ℝ)+1)*(j.centralBinom:ℝ)^2 * (2^2)^2 ≤
            (2^(2*j) * 2^2 : ℝ)^2 from by rw [mul_pow]; gcongr) (by positivity))
        nlinarith [show 0 ≤ (2*(j:ℝ)+1)*(j.centralBinom:ℝ)^2 by positivity]

lemma sign_bound (n : ℕ) : (ret (Trial.uniform _) sign n 1)^2 ≤ 1/(n+1:ℝ) := by
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨j,rfl⟩ := h
    rw [← two_mul]
    have eq : ret (Trial.uniform _) sign (2*j) 1 = (j.centralBinom:ℝ)/2^(2*j) := by
      rw [Nat.centralBinom_eq_two_mul_choose,← probability]
      refine (Trial.runs_length _ _).congr ?_
      intro u hu
      have e : (1*val sign u = 1) ↔ wins u = j := by
        rw [one_mul,← toAdd.injective.eq_iff,displacement,toAdd_one]
        omega
      simp only [e]
    rw [eq,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    simpa [mul_comm] using central_bound j
  obtain ⟨j,rfl⟩ := h
  have eq : ret (Trial.uniform _) sign (2*j+1) 1 = 0 := by
    refine ((Trial.runs_length _ _).congr (g := fun _ => 0) ?_).trans (Trial.avg_const ..)
    intro u hu
    exact ite_eq_right (by rw [one_mul,← toAdd.injective.eq_iff,displacement,toAdd_one]; omega)
  rw [eq,zero_pow (by decide : 2 ≠ 0)]
  positivity

end Cheeger.Speed.Route
