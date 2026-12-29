module

public import Proofs.LayerDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Removing a pair of opposite signs preserves the imbalance. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S : Finset (Fin n)} {g : Vec (Label n h)}


def diag {X : Type} (f : Vec X) : Vec X →ₗ[ℝ] Vec X where
  toFun := fun g x => f x * g x
  map_add' u v := by ext; simp [mul_add]
  map_smul' c u := by ext; simp [mul_left_comm]

abbrev flip : Vec (Label n h) →ₗ[ℝ] Vec (Label n h) := diag target
abbrev op (i : Fin n) : Vec (Label n h) →ₗ[ℝ] Vec (Label n h) := diag (tone i)
abbrev oracle (i : Fin n) : Vec (Label n h) →ₗ[ℝ] Vec (Label n h) :=
  flip.comp (op i)

@[simp] theorem diag_apply {X : Type} (f u : Vec X) (x : X) : diag f u x = f x*u x := rfl
@[simp] theorem twice (v : Vec (Label n h)) : flip (flip v) = v := by
  ext;simp [flip,← mul_assoc]
@[simp] theorem op_twice (v : Vec (Label n h)) (i : Fin n) : op i (op i v) = v := by
  ext;simp [op,← mul_assoc]
theorem commute (i : Fin n) (v : Vec (Label n h)) : op i (flip v) = flip (op i v) := by
  ext;simp [op,flip,mul_left_comm]
theorem commute' (i l : Fin n) (v : Vec (Label n h)) : op i (op l v) = op l (op i v) := by
  ext;simp [op,mul_left_comm]

theorem switch (i : Fin n) (v : Vec (Label n h)) : toggle code i v = oracle i v := by
  ext;simp [toggle,oracle,op,flip,mul_assoc]

def balances (b : ℕ) (S : Finset (Fin n)) (v : Vec (Label n h)) :=
  ∀ x, v x ≠ 0 → ∑ i ∈ S, tone i x = b

theorem balanced_all (hn : b+2*h=n) (v : Vec (Label n h)) : balances b univ v := by
  intro x _
  have e (i : Fin n) : tone i x = 1 - 2*(if i ∈ x.2.val then 1 else 0 : ℝ) := by
    unfold tone;split <;> norm_num
  have he : univ.filter (fun i => i ∈ x.2.val) = x.2.val := by ext;simp
  simp only [e,sum_sub_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one,he,
    card_univ,Fintype.card_fin,x.2.property,←hn]
  push_cast;ring

theorem balances.negate (hb : balances b S g) : balances b S (flip g) := by
  exact fun x hx => hb x (right_ne_zero_of_mul hx)

theorem balances.erase (hb : balances b S g) {i l : Fin n} (hi : i ∈ S) (hl : l ∈ S)
    (hne : i ≠ l) : balances b ((S.erase i).erase l) (op i g-op l g) := by
  intro x hx
  have ne : tone i x ≠ tone l x := by
    intro he;exact hx (by simp [op,he])
  have ht := hb x (by intro he;exact hx (by simp [op,he]))
  rw [←add_sum_erase _ _ hi,←add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,hl⟩),
    ←add_assoc] at ht
  have hp : tone i x + tone l x = 0 := by
    unfold tone at *
    split_ifs at * <;> norm_num at *
  rwa [hp,zero_add] at ht

theorem balances.end_sign (h : balances b S g) (hs : #S=b) {i : Fin n} (hi : i ∈ S) :
    op i g = g := by
  ext x
  by_cases hx : g x = 0
  · simp [op,hx]
  have hi' := h x hx
  have hu : ∑ j ∈ S, tone j x = ∑ _j ∈ S, (1:ℝ) := by simp [hi',hs]
  have ht := (sum_eq_sum_iff_of_le (s:=S) (f:=fun i => tone i x) (g:=fun _ => (1:ℝ))
    (by intro j _;unfold tone; split <;> norm_num)).mp hu i hi
  simp [op,ht]

def offset (u : ℝ) (i : Fin n) (v : Vec (Label n h)) := op i v - u • v

theorem balances.center (h : balances b S g) (hb : 0 < b) (hs : #S=b+2*j) :
    ∑ i ∈ S, offset (ratio b j) i g = 0 := by
  ext x
  by_cases hx : g x=0
  · simp [offset,op,Finset.sum_apply,hx]
  rw [Finset.sum_apply]
  simp only [offset,op,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,diag_apply,
    sum_sub_distrib,←sum_mul,h x hx,sum_const,nsmul_eq_mul,hs,Pi.zero_apply,ratio]
  push_cast;field_simp;ring

end DirectProduct.Layers
