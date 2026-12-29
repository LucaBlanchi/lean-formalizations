module
public import Proofs.Example
@[expose] public section
noncomputable section
namespace Alexander
open Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

abbrev H := ZMod 27 × ZMod 3

def shift (b : ZMod 3) : ZMod 27 := 9 * b.val

def R : H →+ H where
  toFun x := (2*x.1 + shift x.2, 2*x.2)
  map_zero' := by simp [shift]
  map_add' x y := by
    have e : ∀ a b, shift (a+b) = shift a + shift b := by decide
    simp [e]; constructor <;> ring

theorem rbij : Function.Bijective R := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_zero _).mpr
  change ∀ x : H, R x = 0 → x = 0
  decide +kernel

theorem mbij : Function.Bijective (mirror R) := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_zero _).mpr
  change ∀ x : H, mirror R x = 0 → x = 0
  decide +kernel

def loop : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + loop n (fun i => f i.succ)
theorem loop_sum (n : ℕ) (f : Fin n → ℕ) : loop n f = ∑ i, f i := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop, ih, Fin.sum_univ_succ]

def tally (f : H × H → Bool) :=
  loop 27 fun a => loop 3 fun b => loop 27 fun c => loop 3 fun d =>
    if f ((a,b),(c,d)) then 1 else 0

theorem tally_eq (P : H × H → Prop) [DecidablePred P] :
    Nat.card {x // P x} = tally (fun x => decide (P x)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have E := sum_boole (R := ℕ) P univ
  rw [Nat.cast_id] at E
  rw [← E]
  unfold tally
  simp only [loop_sum,Fintype.sum_prod_type,decide_eq_true_eq]
  rfl

set_option maxHeartbeats 800000 in
theorem checkU : Nat.card {x // upper R x} = 243 := by
  unfold upper
  rw [tally_eq]
  decide +kernel
set_option maxHeartbeats 2400000 in
theorem checkL : Nat.card {x // lower R x} = 729 := by
  unfold lower
  rw [tally_eq]
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem checkMU : Nat.card {x // upper (mirror R) x} = 243 := by
  unfold upper
  rw [tally_eq]
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem checkML : Nat.card {x // lower (mirror R) x} = 243 := by
  unfold lower
  rw [tally_eq]
  decide +kernel

theorem concrete :
    Nat.card H = 81 ∧ Function.Bijective R ∧ Function.Bijective (mirror R) ∧
    (special X₃ - (special X₃).transpose).det = 1 ∧
    colors R (special X₃) = 3^14 ∧ colors (mirror R) (special X₃) = 3^15 ∧
    ¬ equivalent R (mirror R) := by
  have hc : Nat.card H = 81 := by simp [H,ZMod.card]
  have he : mirror (mirror R) = R := sub_sub_cancel _ _
  have u : colors R (special X₃) = 3^14 := by
    rw [special_count,countU,countL,checkU,checkML,hc]
    rfl
  have v : colors (mirror R) (special X₃) = 3^15 := by
    rw [special_count,he,countU,countL,checkMU,checkL,hc]
    rfl
  refine ⟨hc,rbij,mbij,special_det X₃,u,v,fun h => ?_⟩
  have e := h _ _ (special_det X₃)
  rw [u,v] at e
  norm_num at e
end Alexander
