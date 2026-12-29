module

public import Proofs.Extraction
import Mathlib.Tactic.Linarith

/-! Composition, reversal and synchronized calls. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A B : Type} [Fintype W] [Fintype A] [Fintype B] {q r : ℕ}
    {U V : CircuitFn A W}

def idGate (W : Type) [Fintype W] : Gate W := ⟨LinearMap.id,fun _ _ => rfl⟩

def Gate.thenGate (G H : Gate W) : Gate W :=
  ⟨H.act.comp G.act,fun u v => by rw [LinearMap.comp_apply,LinearMap.comp_apply,H.preserve,G.preserve]⟩

theorem Circuit.append (h : Circuit A W q U) (k : Circuit A W r V) :
    Circuit A W (q+r) (fun x v => V x (U x v)) := by
  induction k with
  | start => exact h
  | free _ G ih => exact ih.free G
  | query _ P ih => exact ih.query P

theorem Circuit.gate (h : Circuit A W q U) (x : Cube A) : ∃ G : Gate W, ∀ v, U x v = G.act v := by
  induction h with
  | start => exact ⟨idGate _,fun _ => rfl⟩
  | free _ G ih =>
    obtain ⟨H,h⟩ := ih
    exact ⟨H.thenGate G,fun v => congrArg G.act (h v)⟩
  | query _ P ih =>
    obtain ⟨H,h⟩ := ih
    exact ⟨H.thenGate (P.gate x),fun v => congrArg (P.step x) (h v)⟩

theorem Circuit.norm (h : Circuit A W q U) (x : Cube A) (v : Vec W) :
    inner (U x v) (U x v) = inner v v := by
  obtain ⟨G,he⟩ := h.gate x
  rw [he,G.preserve]

theorem Circuit.reverse (h : Circuit A W q U) :
    ∃ V, Circuit A W q V ∧ ∀ x u v, inner (V x u) v = inner u (U x v) := by
  induction h with
  | start => exact ⟨_,.start,fun _ _ _ => rfl⟩
  | free _ G ih =>
    obtain ⟨V,hV,he⟩ := ih
    have hu := (Circuit.start (A:=A) |>.free G.reverse).append hV
    rw [zero_add] at hu
    refine ⟨_,hu,fun x u v => ?_⟩
    dsimp only
    rw [he,symm u,G.adjoint,symm]
  | query _ P ih =>
    obtain ⟨V,hV,he⟩ := ih
    have hu := (Circuit.start (A:=A) |>.query P).append hV
    rw [zero_add,add_comm 1] at hu
    refine ⟨_,hu,fun x u v => ?_⟩
    dsimp only
    rw [he,P.step_adj]

theorem Circuit.pad (h : Circuit A W q U) (hl : q ≤ r) : Circuit A W r U := by
  induction r,hl using Nat.le_induction with
  | base => exact h
  | succ r _ ih => simpa only [Oracle.idle_step] using ih.query (Oracle.idle A W)

theorem Circuit.split (h : Circuit A W (q+r) U) :
    ∃ Y Z, Circuit A W q Y ∧ Circuit A W r Z ∧ ∀ x v, U x v = Z x (Y x v) := by
  generalize he : q+r = t at h
  induction h generalizing q r with
  | start =>
    have : q=0 := by omega
    have : r=0 := by omega
    subst q r
    exact ⟨_,_,.start,.start,fun _ _ => rfl⟩
  | free _ G ih =>
    obtain ⟨Y,Z,hY,hZ,e⟩ := ih he
    exact ⟨Y,_,hY,hZ.free G,fun x v => congrArg G.act (e x v)⟩
  | query h P ih =>
    cases r with
    | zero =>
      rw [add_zero] at he
      subst q
      exact ⟨_,_,h.query P,.start,fun _ _ => rfl⟩
    | succ r =>
      obtain ⟨Y,Z,hY,hZ,e⟩ := ih (Nat.succ.inj he)
      exact ⟨Y,_,hY,hZ.query P,fun x v => congrArg (P.step x) (e x v)⟩

theorem Circuit.ends (h : Circuit A W (q+1) U) :
    ∃ R, ∃ (P : Oracle A W) (G : Gate W), Circuit A W q R ∧
      ∀ x v, U x v = G.act (P.step x (R x v)) := by
  generalize he : q+1 = t at h
  induction h with
  | start => omega
  | free _ G ih =>
    obtain ⟨R,P,H,hR,e⟩ := ih he
    exact ⟨R,P,H.thenGate G,hR,fun x v => congrArg G.act (e x v)⟩
  | query h P =>
    cases Nat.succ.inj he
    exact ⟨_,P,idGate _,h,fun _ _ => rfl⟩

theorem Circuit.constant (h : Circuit A W 0 U) :
    ∃ G : Gate W, ∀ x v, U x v = G.act v := by
  generalize he : 0 = t at h
  induction h with
  | start => exact ⟨idGate _,fun _ _ => rfl⟩
  | free _ G ih =>
    obtain ⟨H,e⟩ := ih he
    exact ⟨H.thenGate G,fun x v => congrArg G.act (e x v)⟩
  | query => omega

def Oracle.left (P : Oracle A W) (B : Type) : Oracle (A ⊕ B) W where
  part := Sum.elim P.part (fun _ => 0)
  adj i v w := by cases i;exact P.adj _ _ _;simp
  idem i v := by cases i;exact P.idem _ _;simp
  disjoint i j h v := by
    cases i <;> cases j <;>simp_all
    exact P.disjoint _ _ h _

def Oracle.right (P : Oracle A W) (B : Type) : Oracle (B ⊕ A) W where
  part := Sum.elim (fun _ => 0) P.part
  adj i v w := by cases i; simp;exact P.adj _ _ _
  idem i v := by cases i; simp;exact P.idem _ _
  disjoint i j h v := by
    cases i <;> cases j <;>simp_all
    exact P.disjoint _ _ h _

theorem Circuit.left (h : Circuit A W q U) (B : Type) [Fintype B] :
    Circuit (A ⊕ B) W q (fun z => U (z ∘ .inl)) := by
  induction h with
  | start => exact .start
  | free _ G ih => exact ih.free G
  | query _ P ih =>
    convert ih.query (P.left B) using 1
    ext z v i
    simp [Oracle.step,Fintype.sum_sum_type,Oracle.left]

theorem Circuit.right (h : Circuit A W q U) (B : Type) [Fintype B] :
    Circuit (B ⊕ A) W q (fun z => U (z ∘ .inr)) := by
  induction h with
  | start => exact .start
  | free _ G ih => exact ih.free G
  | query _ P ih =>
    convert ih.query (P.right B) using 1
    ext z v i
    simp [Oracle.step,Fintype.sum_sum_type,Oracle.right]

end ParityComposition
