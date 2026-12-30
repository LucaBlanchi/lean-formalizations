module
public import Proofs.Shift.Direction

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def Same (v w : Plane) := v = w ∨ v = -w
lemma Same.map {v w : Plane} (h : Same v w) (A : Plane ≃+ Plane) : Same (A v) (A w) :=
  h.imp (congrArg A) (fun e => by rw [e,map_neg])

lemma Same.back {v w : Plane} (A : Plane ≃+ Plane) : Same (A v) (A w) ↔ Same v w :=
  ⟨fun h => by simpa using h.map A.symm,fun h => h.map A⟩

def hit (v b : Plane) := ∃ x : P, Same v (act x b)
def signalAt (r : P → Bool) (v : Plane) := ∃ x : P, Same v (act x base) ∧ r x = true

def lit (u : Bits) (r : P → Bool) (v : Plane) : Prop :=
  (gcd v = 1 ∧ hit v e₁) ∨ (gcd v = 2 ∧ hit (primitive v) e₂) ∨
  (gcd v = 3 ∧ hit (primitive v) base) ∨
  (gcd v = 4 ∧ signalAt r (primitive v)) ∨ (4 < gcd v ∧ u (gcd v) = true)

lemma same_neg (v w : Plane) : Same (-v) w ↔ Same v w := by
  simp only [Same,neg_eq_iff_eq_neg,neg_neg,or_comm]

lemma lit_neg (u : Bits) (r : P → Bool) (v : Plane) : lit u r (-v) ↔ lit u r v := by
  have he : primitive (-v) = -primitive v := map_primitive (AddEquiv.neg _) v
  simp only [lit,he,gcd_neg,hit,signalAt,same_neg]

lemma hit_act (x : P) (v b : Plane) : hit (act x v) b ↔ hit v b := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨x⁻¹*w,by rw [act_mul,← Same.back (act x),← act_mul,mul_inv_cancel,act_one];exact h⟩
  rintro ⟨w,h⟩
  exact ⟨x*w,by rw [act_mul]; exact h.map _⟩

def Move (r s : P → Bool) (x : P) := ∀ w, r w = s (x*w)

lemma signal_act {r s : P → Bool} {x : P} (h : Move r s x) (v : Plane) :
    signalAt s (act x v) ↔ signalAt r v := by
  constructor
  · rintro ⟨w,hv,he⟩
    refine ⟨x⁻¹*w,?_,by rw [h _,mul_inv_cancel_left,he]⟩
    rw [act_mul,← Same.back (act x),← act_mul,mul_inv_cancel,act_one];exact hv
  rintro ⟨w,hv,he⟩
  exact ⟨x*w,by rw [act_mul];exact hv.map _,by rwa [← h]⟩

lemma lit_act {r s : P → Bool} {x : P} (h : Move r s x) (u : Bits) (v : Plane) :
    lit u s (act x v) ↔ lit u r v := by
  simp only [lit,gcd_auto,map_primitive,hit_act,signal_act h]

open Classical in
def paint (u : Bits) (r : P → Bool) : Colour := fun v => if lit u r v ∧ dir v then 1 else 0

lemma active (u : Bits) (r : P → Bool) (v : Plane) (h : lit u r v) :
    sign (paint u r) v = 1 ∨ sign (paint u r) v = -1 := by
  have hv : v ≠ 0 := by
    intro he
    have := (gcd_zero _).mpr he
    unfold lit at h;omega
  by_cases hd : dir v <;> simp [sign,paint,lit_neg,h,dir_neg v hv,hd]

lemma dark (u : Bits) (r : P → Bool) (v : Plane) (h : ¬ lit u r v) : sign (paint u r) v = 0 := by
  simp [sign,paint,lit_neg,h]

lemma reduced (u : Bits) (r : P → Bool) (v : Plane) : bit (paint u r) v = 1 ↔ lit u r v := by
  by_cases h : lit u r v
  · rcases active u r v h with t|t <;> simp [bit,t,h,CharTwo.neg_eq]
  simp [bit,dark u r v h,h]

lemma painted (u : Bits) (r : P → Bool) : Tail (paint u r) u := by
  intro v hv
  by_cases h : u (gcd v) = true
  · exact Or.inl ⟨active _ _ _ (by unfold lit;tauto),h⟩
  exact Or.inr ⟨dark _ _ _ (by intro H; rcases H with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,e⟩ <;> first | omega | exact h e),h⟩

lemma paint_act {r s : P → Bool} {x : P} (h : Move r s x) (u : Bits) (v : Plane) :
    paint u s (act x v) = paint u r v := by
  unfold paint
  split_ifs with a b b <;> first | rfl | simp only [dir_act,lit_act h] at *;tauto

end FiniteResidual.Shift
