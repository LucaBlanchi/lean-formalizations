module

public import Proofs.Threshold
import Mathlib.Tactic.Linarith

/-! The parity character is orthogonal to lower degrees. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {q m n : ℕ} {ε : ℝ}

theorem parity_sign (x : Cube B) : sign (parity B x) = ∏ i, sign (x i) := by
  have h : (∏ i, sign (x i)) = (-1 : ℝ) ^ #{i | x i = true} := by
    simp [sign,← prod_filter]
  rw [h,parity]
  generalize #{i | x i = true} = k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,← ih]
    by_cases h : k%2=1
    · simp [h,show (k+1)%2 ≠ 1 by omega]
    · simp [h,show (k+1)%2 = 1 by omega]

theorem parity_phase (B : Type) [Fintype B] : phase (parity B) (Fintype.card B) := by
  let e := (Fintype.equivFin B).symm
  obtain ⟨U,hU,hu⟩ := char_circuit e
  have hn : inner (1 : Vec Unit) 1 = 1 := by simp [inner]
  refine ⟨Unit,inferInstance,U,1,1,hU,hn,hn,fun x => ?_⟩
  ext j
  cases j
  rw [hu,parity_sign]
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact e.prod_comp fun i => sign (x i)

def flip (i : B) : Cube B ≃ Cube B where
  toFun x j := if j=i then !(x j) else x j
  invFun x j := if j=i then !(x j) else x j
  left_inv x := by ext j;by_cases h : j=i <;>simp [h]
  right_inv x := by ext j;by_cases h : j=i <;>simp [h]

theorem parity_flip (i : B) (x : Cube B) :
    sign (parity B (flip i x)) = - sign (parity B x) := by
  rw [parity_sign,parity_sign,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => sign (x j)) (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, sign (flip i x j) = ∏ j ∈ univ.erase i, sign (x j) :=
    prod_congr rfl fun j hj => by simp [flip,(mem_erase.mp hj).1]
  rw [he]
  cases h : x i <;> simp [flip,h]

theorem parity_orthogonal {u : Vec (Cube B)} (hu : u ∈ low B q) (hq : q ≤ Fintype.card B) :
    inner (fun x => sign (parity B x)) u = 0 := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [add_right,h,k,add_zero]
  | smul _ _ _ h => rw [scale_right,h,mul_zero]
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    have hh : ¬ Function.Surjective a := by
      intro h
      have hh := Fintype.card_le_of_surjective a h
      rw [Fintype.card_fin] at hh
      omega
    unfold Function.Surjective at hh
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have he (x : Cube B) : character a (flip i x) = character a x :=
      prod_congr rfl fun j _ => by simp [flip,hi j]
    have eq := (flip i).sum_comp (fun x => sign (parity B x)*character a x)
    simp only [parity_flip,he,neg_mul,sum_neg_distrib] at eq
    unfold inner
    linarith

theorem parity_bounds (B : Type) [Fintype B] :
    td (parity B) = Fintype.card B ∧ L₀ (parity B) = Fintype.card B := by
  obtain ⟨ε,hε,he,eq⟩ := td_attained (parity B)
  obtain ⟨u,hu,hs⟩ := witness (ampl_L (parity B) hε) he
  have hlow : Fintype.card B ≤ td (parity B) := by
    by_contra! h
    have hpos : 0 < inner (fun x => sign (parity B x)) u :=
      sum_pos (fun x _ => hs x) ⟨fun _ => false,mem_univ _⟩
    exact hpos.ne' (parity_orthogonal hu (by omega))
  have hmid := td_lower (parity B) (le_refl 0) (by norm_num)
  have hhi := (ampl_iff (le_refl 0)).mp (phase_iff.mp (parity_phase B))
  rw [← L_zero];omega

theorem parity_add (f : Cube A → Bool) (B : Type) [Fintype B] (hε : 0 ≤ ε) (he : ε < 1/2) :
    L (xorFn f (parity B)) ε = L f ε + Fintype.card B := by
  obtain ⟨h,k⟩ := xor_bounds f (parity B) hε he
  rw [(parity_bounds B).1] at h
  rw [(parity_bounds B).2] at k
  exact le_antisymm k h

theorem parity_error (f : Cube A → Bool) (hB : Fintype.card B = 2*m) (r : ℕ) :
    error (xorFn f (parity B)) (r+m) = error f r := by
  unfold error
  congr 1
  ext ε
  simp only [Set.mem_ofPred,decision_iff]
  by_cases h : 0 ≤ ε
  · by_cases he : ε < 1/2
    · rw [ampl_iff h,ampl_iff h,parity_add f B h he,hB]
      rw [mul_add,Nat.add_le_add_iff_right]
    · exact iff_of_true ⟨h,fair (le_of_not_gt he)⟩ ⟨h,fair (le_of_not_gt he)⟩
  simp [h]

end ParityComposition
