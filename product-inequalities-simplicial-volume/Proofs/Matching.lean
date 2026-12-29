module

public import Proofs.Singular

@[expose] public section
open Finset
namespace ProductVolume.Chain
noncomputable section

variable {A B D : Type*}

theorem expand (x : Chain A) : (∑ i ∈ Finsupp.support x, Finsupp.toFun x i • basis i) = x := by
  change (∑ i ∈ Finsupp.support x, Finsupp.toFun x i • Finsupp.single i (1:ℝ)) = x
  simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single x

section
variable [DecidableEq B] (r : A → B) (x : Chain A)

theorem fibre_zero (h : bind (fun a => basis (r a)) x = 0) (i : A) :
    ∑ j ∈ Finsupp.support x, (if r j = r i then Finsupp.toFun x j else 0) = 0 := by
  nth_rw 1 [← expand x] at h
  rw [map_sum] at h
  simp only [map_smul,bind_basis] at h
  let L : Chain B →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun b => if b = r i then (1:ℝ) else 0)
  have he (b : B) : L (basis b) = if b = r i then 1 else 0 := by
    unfold L basis
    rw [Finsupp.linearCombination_single,one_smul]
  have E := congrArg L h
  simpa only [map_sum,map_smul,he,smul_eq_mul,mul_ite,mul_one,mul_zero,map_zero] using E

def total (b : B) : ℝ :=
  ∑ j ∈ Finsupp.support x, if r j = b then |Finsupp.toFun x j| else 0

private theorem total_pos (i : A) (hi : i ∈ Finsupp.support x) : 0 < total r x (r i) := by
  have hp : 0 < |Finsupp.toFun x i| := abs_pos.mpr (Finsupp.mem_support_iff.mp hi)
  have he : |Finsupp.toFun x i| ≤ total r x (r i) := by
    unfold total
    simpa only [ite_true] using single_le_sum (f := fun j =>
      if r j = r i then |Finsupp.toFun x j| else 0) (fun j _ => by split <;> positivity) hi
  exact hp.trans_le he

/-- Antisymmetric mass transport between positive and negative simplices
within each fibre. Division by zero is irrelevant off the support. -/
def flux (i j : A) : ℝ :=
  if r j = r i then
    (Finsupp.toFun x i * |Finsupp.toFun x j| - |Finsupp.toFun x i| * Finsupp.toFun x j)
    / total r x (r i) else 0

theorem flux_reverse (i j : A) : flux r x i j = -flux r x j i := by
  unfold flux
  by_cases e : r j = r i
  · simp [e]; ring
  · simp [e,Ne.symm e]

theorem flux_row (h : bind (fun a => basis (r a)) x = 0) (i : A)
    (hi : i ∈ Finsupp.support x) :
    (∑ j ∈ Finsupp.support x, flux r x i j) = Finsupp.toFun x i := by
  have e (j : A) : flux r x i j =
      (Finsupp.toFun x i * (if r j = r i then |Finsupp.toFun x j| else 0) -
        |Finsupp.toFun x i| * (if r j = r i then Finsupp.toFun x j else 0)) /
        total r x (r i) := by
    unfold flux
    split <;> simp
  simp_rw [e]
  simp only [div_eq_mul_inv]
  rw [←sum_mul,sum_sub_distrib,←mul_sum,←mul_sum,fibre_zero r x h,mul_zero,sub_zero,←div_eq_mul_inv]
  exact mul_div_cancel_right₀ _ (total_pos r x i hi).ne'

theorem flux_mass (h : bind (fun a => basis (r a)) x = 0) (i : A)
    (hi : i ∈ Finsupp.support x) :
    (∑ j ∈ Finsupp.support x, |flux r x i j|) = |Finsupp.toFun x i| := by
  have ht := total_pos r x i hi
  rcases le_total 0 (Finsupp.toFun x i) with e|e
  · have hh (j : A) : 0 ≤ flux r x i j := by
      unfold flux
      split
      · rw [abs_of_nonneg e]
        exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) e)) ht.le
      · exact le_rfl
    simp_rw [abs_of_nonneg (hh _)]
    rw [flux_row r x h i hi,abs_of_nonneg e]
  · have hh (j : A) : flux r x i j ≤ 0 := by
      unfold flux
      split
      · rw [abs_of_nonpos e,neg_mul]
        apply div_nonpos_of_nonpos_of_nonneg _ ht.le
        rw [sub_nonpos,←mul_neg]
        exact mul_le_mul_of_nonpos_left (neg_le_abs _) e
      · exact le_rfl
    simp_rw [abs_of_nonpos (hh _)]
    rw [sum_neg_distrib,flux_row r x h i hi,abs_of_nonpos e]

end

/-- Isometric gluing by signed mass transport. The two projections are
the given chain and its negative, and the lift has controlled norm. -/
theorem match_faces (r : A → B) (x : Chain A) (hx : bind (fun a => basis (r a)) x = 0)
    (L R : Chain D →ₗ[ℝ] Chain A)
    (g : A → A → Chain D) (gl : ∀ i j, r i = r j → L (g i j) = basis i)
    (gr : ∀ i j, r i = r j → R (g i j) = basis j)
    (gb : ∀ i j, ‖g i j‖ ≤ 1) :
    ∃ z, L z = x ∧ R z = -x ∧ ‖z‖ ≤ ‖x‖ := by
  classical
  let z := ∑ i ∈ Finsupp.support x, ∑ j ∈ Finsupp.support x, flux r x i j • g i j
  refine ⟨z,?_,?_,?_⟩
  · unfold z
    simp only [map_sum,map_smul]
    refine Eq.trans ?_ (expand x)
    refine sum_congr rfl fun i hi => ?_
    have e (j : A) : flux r x i j • L (g i j) = flux r x i j • basis i := by
      by_cases h : r i = r j
      · rw [gl i j h]
      · simp [flux,Ne.symm h]
    simp_rw [e]
    rw [←sum_smul,flux_row r x hx i hi]
  · unfold z
    simp only [map_sum,map_smul]
    rw [sum_comm]
    refine Eq.trans ?_ (congrArg Neg.neg (expand x))
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e (j : A) : flux r x j i • R (g j i) = -(flux r x i j • basis i) := by
      rw [flux_reverse r x j i,neg_smul]
      by_cases h : r j = r i
      · rw [gr j i h]
      · simp [flux,h]
    simp_rw [e]
    rw [sum_neg_distrib,←sum_smul,flux_row r x hx i hi]
  · refine (norm_sum_le _ _).trans ?_
    rw [norm_sum x]
    refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
    rw [Real.norm_eq_abs,←flux_mass r x hx i hi]
    refine sum_le_sum fun j _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (gb _ _)

end
end ProductVolume.Chain
