module

public import Proofs.BiasExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {m : Option ℕ} {k : ℕ} {i : ι} {S : Finset ι}

omit [Fintype ι] in
theorem mix_insert (hi : i ∉ S) (p : ℝ) :
    mix p (insert i S) = fun b => bit p (b i)*mix p S b := by
  funext b
  rw [mix,prod_insert hi];rfl

theorem mix_indep (hi : i ∉ S) (p : ℝ) :
    mean p (mix p (insert i S)) = 0 := by
  have he : jump i (mix p S) = fun _ => 0 := by
    funext b
    rw [jump,sub_eq_zero,mix,mix]
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji,Function.update_of_ne hji]
  rw [mix_insert hi,ibp,he,mean_const,mul_zero]

theorem mix_merge (hi : i ∈ S) (p : ℝ) (m : Option ℕ) :
    avg m p (fun b => bit p (b i)*mix p S b) =
      skew p*avg m p (mix p S) + bernVar p*avg m p (mix p (S.erase i)) := by
  have he (b : Bits ι) : bit p (b i)*mix p S b =
      skew p*mix p S b + bernVar p*mix p (S.erase i) b := by
    have hu := mix_insert (notMem_erase i S) p
    rw [insert_erase hi] at hu
    rw [hu,←mul_assoc,bit_sq,add_mul,mul_assoc]
  simp_rw [he]
  rw [avg_add,avg_mul,avg_mul]

theorem mix_layer (hm : admissible (Fintype.card ι) p (some k)) (hi : i ∉ S) :
    ((Fintype.card ι:ℂ)-S.card) * layerMean k (mix p (insert i S)) =
      -∑ j ∈ S, (skew p*layerMean k (mix p S) + bernVar p*layerMean k (mix p (S.erase j))) := by
  let f (j : ι) (b : Bits ι) := bit p (b j)*mix p S b
  have hh : (∑ j, avg (some k) p (f j)) = 0 := by
    rw [←avg_sum,avg,layerMean]
    rw [sum_eq_zero (fun T hT => ?_),zero_div]
    simp only [f,←sum_mul,total_bit hm hT,zero_mul]
  rw [←sum_add_sum_compl S] at hh
  have h1 (j : ι) (hj : j ∈ Sᶜ) : avg (some k) p (f j) = layerMean k (mix p (insert i S)) := by
    rw [mix_insert hi]
    exact exchange_extra k p hi (mem_compl.mp hj)
  have h2 (j : ι) (hj : j ∈ S) : avg (some k) p (f j) =
      skew p*layerMean k (mix p S) + bernVar p*layerMean k (mix p (S.erase j)) :=
    mix_merge hj p (some k)
  rw [sum_congr rfl h1,sum_congr rfl h2,sum_const,nsmul_eq_mul,card_compl,
    Nat.cast_sub (card_le_univ _)] at hh
  exact eq_neg_of_add_eq_zero_right hh

def moment (m : Option ℕ) (n : ℕ) (p : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | r+2 => -fixedTerm m * ((r:ℂ)+1) *
      (skew p * moment m n p (r+1) + bernVar p * moment m n p r) / ((n:ℂ)-(r+1))

theorem mix_mean (hm : admissible (Fintype.card ι) p m) (hq : p ≤ 1) (S : Finset ι) :
    avg m p (mix p S) = moment m (Fintype.card ι) p S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    cases S using Finset.induction_on with
    | empty =>
      simp only [card_empty,moment]
      exact avg_const hm hq 1
    | @insert i T hi _ =>
      rw [card_insert_of_notMem hi]
      cases m with
      | none =>
        rw [avg,mix_indep hi]
        cases T.card <;> simp [moment,fixedTerm]
      | some k =>
        have hh := mix_layer hm hi
        have hlt : T.card < Fintype.card ι := by
          have h := card_le_univ (insert i T)
          rw [card_insert_of_notMem hi] at h;exact h
        have hn : (Fintype.card ι:ℂ)-T.card ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
        change layerMean k _ = _
        rw [←mul_right_inj' hn,hh]
        have hsub : T ⊂ insert i T := ssubset_insert hi
        have he (j : ι) (hj : j ∈ T) :
            skew p*layerMean k (mix p T) + bernVar p*layerMean k (mix p (T.erase j)) =
            skew p*moment (some k) (Fintype.card ι) p T.card +
            bernVar p*moment (some k) (Fintype.card ι) p (T.card-1) := by
          rw [←card_erase_of_mem hj]
          exact congrArg₂ (·+·) (congrArg (skew p*·) (ih T hsub))
            (congrArg (bernVar p*·) (ih _ ((erase_subset _ _).trans_ssubset hsub)))
        rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
        cases hc : T.card with
        | zero => simp [moment]
        | succ r =>
          rw [moment.eq_3]
          simp only [Nat.succ_sub_one,Nat.cast_succ,fixedTerm,Option.isSome_some,ite_true,Complex.ofReal_one]
          rw [hc,Nat.cast_succ] at hn
          field_simp


end Bias

end ManovaMoments
