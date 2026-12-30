module

public import Proofs.Single.Span

public import Proofs.Single.Compression

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
open Double
open Finset
variable [Fintype J]
variable {A Y : Type}
def pad (σ : A → H) : Y ⊕ A → H := Sum.elim (fun _ => 1) σ
variable (σ : A → H) (g : Bool → H) (e : Expr Y A)

lemma flat (t : FreeGroup (Frame J (Y ⊕ A)) →* H)
    (ht : ∀ a, t (of a) = frame g (pad σ) a) :
    t (Double.edge (tail J e.word)) = 1 := by
  rw [halves]
  have hc : handles (fun j b => t (of (handle j b))) (univ : Finset J).toList = 1 := by
    generalize (univ : Finset J).toList = l
    induction l with
    | nil => rfl
    | cons j l ih => rw [handles,ih]; simp [ht,handle,frame,Power.comm]
  rw [hc,ht,ht]
  simp only [pin,frame,Power.comm,one_mul,inv_one]
  induction e with
  | atom y => simp [Expr.word,ht,port,frame,pad]
  | zero => simp [Expr.word]
  | sub a b ha hb => simp [Expr.word,ha,hb]
  | shift a e he => simp [Expr.word,he]

lemma linear (t : FreeGroup (Frame J (Y ⊕ A)) →* Lift K H)
    (ht : ∀ a, (t (of a)).base = frame g (pad σ) a) :
    t (Double.edge (tail J e.word)) = Lift.up (Expr.eval (Expr.trans K σ)
      (fun y => (t (of (port (.inl y)))).fibre) e) := by
  rw [halves,handles_one _ _ (by intros; rw [ht]; rfl),one_mul]
  rw [Power.comm,Lift.up_commute (t (of (pin true))) (t (of (pin false))) (by rw [ht]; rfl) (by rw [ht]; rfl),mul_inv_cancel_right,
    mul_inv_cancel,one_mul]
  apply Expr.linearize
  · intro y
    rw [FreeGroup.lift_apply_of]
    apply Lift.ext
    · rw [ht]; rfl
    rfl
  intro a
  rw [FreeGroup.lift_apply_of,ht]
  rfl

variable (μ : Letters J (Y ⊕ A) → H)
    (hl : ∀ a, μ (.inl a) = frame g (pad σ) a)
    (hr : ∀ a, μ (.inr a) = frame g (pad σ) a)
include hl hr in
theorem delta_column (f : Letters J (Y ⊕ A) → H → K) :
    delta e.word K μ f =
      Expr.eval (Expr.trans K σ) (fun y => f (.inl (port (.inl y)))) e -
      Expr.eval (Expr.trans K σ) (fun y => f (.inr (port (.inl y)))) e := by
  rw [delta_apply,both]
  change (valued μ f true (Double.edge _) * (valued μ f false (Double.edge _))⁻¹).fibre = _
  rw [linear σ g e _ (by intro a; rw [valued_left]; exact hl a),
      linear σ g e _ (by intro a; rw [valued_right]; exact hr a),Lift.up_sub]
  simp only [valued_left,valued_right,Lift.up]

include hl hr in
lemma equal_image [Fintype Y] (F : Y → Expr Unit A) :
    (delta (column F).word K μ).range = (action K (invmark σ) F).range := by
  have he : invmark (invmark σ) = σ := funext fun a => inv_inv _
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨(fun y => f (.inl (port (.inl y)))) - (fun y => f (.inr (port (.inl y)))),?_⟩
    rw [delta_column σ g _ μ hl hr,map_sub]
    simp [action,he]
  rintro ⟨v,rfl⟩
  let f : Letters J (Y ⊕ A) → H → K
    | .inl (.inr (.inr (.inr (.inl y)))) => v y
    | _ => 0
  refine ⟨f,?_⟩
  rw [delta_column σ g _ μ hl hr]
  simp [action,he,f,port]
  exact Expr.eval_zero _ _

end PadicBetti.Single
