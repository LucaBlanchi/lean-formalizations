module

public import Proofs.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {p : ℝ}

def support (b : Bits ι) := univ.filter (fun i => b i=true)
def pop (b : Bits ι) : ℝ := (support b).card

omit [DecidableEq ι] in
theorem pop_sum (b : Bits ι) : pop b = ∑ i, if b i then (1:ℝ) else 0 := by
  simp [pop,support]

def subsets (ι : Type) [Fintype ι] [DecidableEq ι] : Bits ι ≃ Finset ι where
  toFun := support
  invFun := bitsOf
  left_inv := fun b => funext fun i => by simp [bitsOf,support]
  right_inv := fun S => by ext i;simp [bitsOf,support]

theorem mass_bits (p : ℝ) (S : Finset ι) :
    mass p (bitsOf S) = p^S.card * (1-p)^(Fintype.card ι-S.card) := by
  rw [mass,←Finset.prod_mul_prod_compl S]
  have h1 (i : ι) (hi : i∈S) : prob p (bitsOf S i) = p := by simp [prob,bitsOf,hi]
  have h2 (i : ι) (hi : i∈Sᶜ) : prob p (bitsOf S i) = 1-p := by
    simp [prob,bitsOf,mem_compl.mp hi]
  rw [prod_congr rfl h1,prod_congr rfl h2,prod_const,prod_const,Finset.card_compl]

theorem bern_sum (p : ℝ) (f : Finset ι → ℝ) :
    E p (fun b => f (support b)) =
    ∑ S, p^S.card * (1-p)^(Fintype.card ι-S.card) * f S := by
  apply Fintype.sum_equiv (subsets ι)
  intro b
  change _ = _ * _ * f (support b)
  rw [←mass_bits,show bitsOf ((subsets ι) b)=b from (subsets ι).left_inv b]

theorem bern_ave (p : ℝ) (f : Finset ι → ℝ) :
    E p (fun b => f (support b)) = E p (fun b : Bits ι => ave f (support b).card) := by
  rw [bern_sum,bern_sum p (fun S : Finset ι => ave f S.card)]
  have he (S : Finset ι) (_ : S∈univ) : S.card∈range (Fintype.card ι+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  rw [←sum_fiberwise_of_maps_to he,←sum_fiberwise_of_maps_to he
    (fun S : Finset ι => p^S.card*(1-p)^(Fintype.card ι-S.card)*ave f S.card)]
  refine sum_congr rfl fun j hj => ?_
  have hL : univ.filter (fun S : Finset ι => S.card = j) = layer ι j := by
    ext S;simp [mem_layer]
  rw [hL]
  have hl (g : Finset ι → ℝ) :
      ∑ S ∈ layer ι j, p^S.card*(1-p)^(Fintype.card ι-S.card)*g S =
      p^j*(1-p)^(Fintype.card ι-j)*∑ S ∈ layer ι j, g S := by
    rw [mul_sum]
    exact sum_congr rfl fun S hS => by rw [(mem_layer _).mp hS]
  rw [hl f,hl (fun S : Finset ι => ave f S.card),
    sum_congr rfl (fun S hS => congrArg (ave f) ((mem_layer S).mp hS)),sum_const,nsmul_eq_mul,ave,
    mul_div_cancel₀ _ (layer_pos (Nat.le_of_lt_succ (mem_range.mp hj))).ne']

end ManovaMoments
