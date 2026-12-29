module
public import Proofs.Response
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

open Multiplicative
abbrev Circle (n : ℕ) := Multiplicative (ZMod n)
def plus (n k : ℕ) : Circle n := ofAdd (k : ZMod n)
def orientation (n : ℕ) : Bool → Circle n := fun i =>
  if i then ofAdd (1 : ZMod n) else ofAdd (-1 : ZMod n)

variable {n : ℕ} [NeZero n]

theorem orientation_mark (hn : 3 ≤ n) : Sym (orientation n) := by
  have one : (1:ZMod n) ≠ 0 := by
    intro e
    have hh := congrArg ZMod.val e
    rw [← Nat.cast_one, ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hh
    omega
  have ne : (1:ZMod n) ≠ -1 := by
    intro e
    have he : (2:ZMod n) = 0 := by rw [show (2:ZMod n) = 1+1 by norm_num];exact eq_neg_iff_add_eq_zero.mp e
    have hh := congrArg ZMod.val he
    rw [← Nat.cast_ofNat,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hh
    omega
  constructor
  · intro i j
    cases i <;> cases j <;> intro e
    · rfl
    · exact (ne (congrArg toAdd e.symm)).elim
    · exact (ne (congrArg toAdd e)).elim
    · rfl
  · intro i
    cases i <;> simp [orientation,one]
  · intro i; exact ⟨!i,by cases i <;> simp [orientation]⟩
  apply top_unique
  intro g _
  let H := Subgroup.closure (range (orientation n))
  have hg (k : ℕ) : plus n k ∈ H := by
    induction k with
    | zero => simp [plus]
    | succ k ih =>
      have one' : ofAdd (1: ZMod n) ∈ H := Subgroup.subset_closure ⟨true,rfl⟩
      simpa only [plus,Nat.cast_succ,ofAdd_add] using H.mul_mem ih one'
  change g ∈ H
  simpa [plus] using hg g.toAdd.val

def cycleKernel (n : ℕ) (y : ℝ) (g : Circle n) :=
  (y^g.toAdd.val + y^(n-g.toAdd.val))/(1+y^n)

theorem cycle_nat (y : ℝ) (k : ℕ) (hk : k ≤ n) :
    cycleKernel n y (plus n k) = (y^k + y^(n-k))/(1+y^n) := by
  rcases hk.eq_or_lt with rfl|h
  · simp [cycleKernel,plus,add_comm]
  simp [cycleKernel,plus,ZMod.val_natCast,Nat.mod_eq_of_lt h]

omit [NeZero n] in
theorem next_cycle (k : ℕ) :
    plus n k * orientation n true = plus n (k+1) := by
  simp [orientation,plus,ofAdd_add]

omit [NeZero n] in
theorem prev_cycle (k : ℕ) :
    plus n (k+1) * orientation n false = plus n k := by
  simp [orientation,plus,ofAdd_add]

theorem cycle_response (hn : 3 ≤ n) {w y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (he : (1-y^2)*(1-y^n) = w⁻¹*y*(1+y^n)) :
    Response (orientation n) w (y⁻¹+y-w⁻¹) := by
  have hp : 0 < 1 + y^n := by positivity
  have eq : w⁻¹ + (y⁻¹+y-w⁻¹) = y⁻¹+y := by ring
  refine ⟨cycleKernel n y,?_,fun g => by unfold cycleKernel;positivity,⟨2,fun g => ?_⟩,?_⟩
  · simp [cycleKernel,div_self hp.ne']
  · apply (div_le_iff₀ hp).mpr
    linarith [show y^(n-g.toAdd.val) ≤ 1 from pow_le_one₀ hy.le hu,
      show y^g.toAdd.val ≤ 1 from pow_le_one₀ hy.le hu,
      pow_pos hy n]
  intro g
  rw [adj,Fintype.sum_bool,eq]
  by_cases hg : g = 1
  · subst g
    have e : plus n n = 1 := by simp [plus]
    have h1 : plus n 0 = 1 := by simp [plus]
    have et := next_cycle (n := n) 0
    rw [h1] at et
    have ef := prev_cycle (n := n) (n-1)
    rw [Nat.sub_add_cancel (by omega),e] at ef
    rw [et,ef,← h1,cycle_nat _ _ (by omega),cycle_nat _ _ (by omega),cycle_nat _ _ (by omega)]
    rw [mass,ite_eq_left h1]
    have hpow : y^(n-1)*y = y^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [Nat.sub_sub_self (by omega : 1 ≤ n),Nat.sub_zero,pow_zero,pow_one,div_self hp.ne']
    field_simp
    simp only [div_eq_mul_inv,zero_add]
    linarith
  obtain ⟨k,hk,hg'⟩ : ∃ k, k+2 ≤ n ∧ g = plus n (k+1) := by
    have h0 : g.toAdd.val ≠ 0 := by
      intro e
      have hh := ZMod.natCast_zmod_val g.toAdd
      rw [e,Nat.cast_zero] at hh
      exact hg (congrArg ofAdd hh.symm)
    have h := ZMod.val_lt g.toAdd
    exact ⟨g.toAdd.val - 1,by omega,by simp [plus,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]⟩
  rw [mass,ite_eq_right hg,hg',next_cycle,prev_cycle,cycle_nat _ _ hk,
     cycle_nat _ _ (by omega),cycle_nat _ _ (by omega)]
  have he' : n-k = (n-(k+2))+2 := by omega
  rw [he',show n-(k+1) = n-(k+2)+1 by omega,pow_add y _ 2,pow_add y _ 2,pow_succ,
    pow_succ y (n-(k+2)),mul_zero,sub_zero]
  field_simp
  ring

end
end SpectralRadii.Walk
