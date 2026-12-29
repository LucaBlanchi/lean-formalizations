module

public import Proofs.AllSigns
public import Proofs.SOSDefinitions
import Mathlib.Tactic.Linarith

/-! Exact AND. A nonzero accepting coordinate is supported at one point. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {q : ℕ} {f : Cube A → Bool}

theorem exact_sos (h : decision f 0 q) : sos f q := by
  obtain ⟨W,hw,U,a,M,hU,ha,_,he⟩ := h
  have eq (x : Cube A) : M.act (U x a) = sign (f x) • U x a := by
    apply sub_eq_zero.mp
    apply definite
    apply le_antisymm _ (pos _)
    rw [sub_left,sub_right,sub_right,M.preserve,scale_left,scale_right,scale_left,scale_right,
      hU.norm,ha,mul_one,sign_mul,symm (M.act _)]
    linarith [he x]
  intro b
  let R : Op W := (2:ℝ)⁻¹ • (LinearMap.id + sign b • M.act)
  refine ⟨W,hw,fun x => R (U x a),op_low R (hU.low a),fun x => ?_⟩
  have e : R (U x a) = ((2:ℝ)⁻¹ * (1+sign b * sign (f x))) • U x a := by
    simp [R,eq,smul_smul];rw [← add_smul,mul_add,mul_one,mul_assoc]
  dsimp only
  rw [e,scale_left,scale_right,hU.norm,ha]
  cases b <;> cases f x <;>norm_num

theorem point_lower (x : Cube A) {u : Vec (Cube A)} (hu : u ∈ low A (q+1))
    (h : u x ≠ 0) (hh : ∀ y, y ≠ x → u y = 0) : Fintype.card A ≤ q := by
  by_contra! hq
  have he := parity_orthogonal hu (by omega)
  rw [inner,sum_eq_single x] at he
  · cases e : parity A x <;>simp [e,h] at he
  · intro y _ hy;simp [hh y hy]
  · simp

theorem and_lower (h : sos (conjunction A) q) : Fintype.card A ≤ q := by
  obtain ⟨I,hi,v,hv,he⟩ := h true
  let x : Cube A := fun _ => true
  have hz : ∃ i,v x i ≠ 0 := by
    by_contra! heq
    have e : v x = 0 := funext heq
    specialize he x
    rw [e,zero_left] at he
    simp [conjunction,x] at he
  obtain ⟨i,hi⟩ := hz
  apply point_lower x (hv i) hi
  intro y hy
  have h : v y = 0 := definite (by simpa [conjunction,hy,x] using he y)
  rw [h];rfl

theorem and_cost (A : Type) [Fintype A] [Nonempty A] : L₀ (conjunction A) = 2*Fintype.card A - 1 := by
  have hu := universal_phase (conjunction A)
  have hq : decision (conjunction A) 0 (Q (conjunction A) 0) := by
    rw [decision_iff,ampl_iff le_rfl,Q_half _ le_rfl]
    omega
  have hl := and_lower (exact_sos hq)
  rw [Q_half _ le_rfl,L_zero] at hl
  omega

theorem and_parity (A B : Type) [Fintype A] [Fintype B] [Nonempty A] :
    Q (xorFn (conjunction A) (parity B)) 0 = Fintype.card A + Fintype.card B/2 := by
  rw [Q_half _ le_rfl,parity_add _ _ le_rfl (by norm_num),L_zero,and_cost]
  have := Fintype.card_pos (α:=A)
  omega

end ParityComposition
