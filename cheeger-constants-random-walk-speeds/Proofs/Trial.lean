module

public import Proofs.Walk
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public noncomputable section

namespace Cheeger.Speed
open Finset Classical

/-- Finite experiments, allowing later choices to depend on earlier ones. -/
inductive Trial (α : Type) : Type 1
  | pure (a : α)
  | choose (ι : Type) [Fintype ι] [Nonempty ι] (k : ι → Trial α)

namespace Trial
variable {α β γ : Type}

def avg : Trial α → (α → ℝ) → ℝ
  | pure a, f => f a
  | choose ι k, f => (∑ i, avg (k i) f) / Fintype.card ι

def All : Trial α → (α → Prop) → Prop
  | pure a, P => P a
  | choose _ k, P => ∀ i, All (k i) P

def bind : Trial α → (α → Trial β) → Trial β
  | pure a, k => k a
  | choose ι f, k => choose ι fun i => bind (f i) k

def map (t : Trial α) (f : α → β) := t.bind fun a => pure (f a)

def uniform (α : Type) [Fintype α] [Nonempty α] : Trial α := choose α pure

variable (t : Trial α)

@[simp] theorem avg_pure (a : α) (f : α → ℝ) : (pure a).avg f = f a := rfl
@[simp] theorem all_pure (a : α) (P : α → Prop) : (pure a).All P ↔ P a := Iff.rfl

theorem avg_bind (k : α → Trial β) (g : β → ℝ) :
    (t.bind k).avg g = t.avg (fun a => (k a).avg g) := by
  induction t with
  | pure => rfl
  | choose ι _ ih => simp only [bind,avg,ih]

theorem all_bind (k : α → Trial β) (P : β → Prop) :
    (t.bind k).All P ↔ t.All (fun a => (k a).All P) := by
  induction t with
  | pure => rfl
  | choose ι _ ih => simp only [bind,All,ih]

@[simp] theorem avg_map (f : α → β) (g : β → ℝ) :
    (t.map f).avg g = t.avg (fun a => g (f a)) := t.avg_bind _ _

@[simp] theorem all_map (f : α → β) (P : β → Prop) :
    (t.map f).All P ↔ t.All (fun a => P (f a)) := t.all_bind _ _

theorem avg_uniform [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniform α).avg f = (∑ a, f a) / Fintype.card α := rfl

@[simp] theorem all_uniform [Fintype α] [Nonempty α] (P : α → Prop) :
    (uniform α).All P ↔ ∀ a, P a := Iff.rfl

@[simp] theorem avg_const (c : ℝ) : t.avg (fun _ => c) = c := by
  induction t with
  | pure => rfl
  | choose ι _ ih =>
    simp only [avg,ih,sum_const,card_univ,nsmul_eq_mul]
    have := Fintype.card_pos (α := ι)
    field_simp

theorem avg_add (f g : α → ℝ) :
    t.avg (fun a => f a + g a) = t.avg f + t.avg g := by
  induction t with
  | pure => rfl
  | choose _ _ ih => simp only [avg,ih,sum_add_distrib,add_div]

theorem avg_sub (f g : α → ℝ) :
    t.avg (fun a => f a - g a) = t.avg f - t.avg g := by
  induction t with
  | pure => rfl
  | choose _ _ ih => simp only [avg,ih,sum_sub_distrib,sub_div]

theorem avg_mul (c : ℝ) (f : α → ℝ) :
    t.avg (fun a => c * f a) = c * t.avg f := by
  induction t with
  | pure => rfl
  | choose _ _ ih => simp only [avg,ih,← mul_sum,mul_div_assoc]

theorem avg_mul' (c : ℝ) (f : α → ℝ) :
    t.avg (fun a => f a * c) = t.avg f * c := by
  simp only [mul_comm _ c,avg_mul]

theorem avg_sum (s : Finset β) (f : α → β → ℝ) :
    t.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, t.avg (fun a => f a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s e ih => simp only [sum_insert e,avg_add,ih]

theorem interchange (u : Trial β) (f : α → β → ℝ) :
    t.avg (fun a => u.avg (f a)) = u.avg (fun b => t.avg (fun a => f a b)) := by
  induction u with
  | pure => rfl
  | choose _ _ ih => simp only [avg,div_eq_mul_inv,avg_mul',avg_sum,ih]

theorem all_of_forall {P : α → Prop} (h : ∀ a, P a) : t.All P := by
  induction t with
  | pure => apply h
  | choose _ _ ih => exact ih

variable {t} {P Q : α → Prop} {f g : α → ℝ}

theorem All.imp (h : t.All P) (r : ∀ a, P a → Q a) : t.All Q := by
  induction t with
  | pure => exact r _ h
  | choose _ _ ih => exact fun i => ih i (h i)

theorem All.and (h : t.All P) (k : t.All Q) : t.All (fun a => P a ∧ Q a) := by
  induction t with
  | pure => exact ⟨h,k⟩
  | choose _ _ ih => exact fun i => ih i (h i) (k i)

theorem All.avg_le (h : t.All (fun a => f a ≤ g a)) : t.avg f ≤ t.avg g := by
  induction t with
  | pure => exact h
  | choose _ _ ih => exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih i (h i)) (by positivity)

theorem All.mono (h : t.All P) (r : ∀ a, P a → f a ≤ g a) : t.avg f ≤ t.avg g :=
  (h.imp r).avg_le

theorem All.congr (h : t.All P) (r : ∀ a, P a → f a = g a) : t.avg f = t.avg g :=
  le_antisymm (h.mono fun a ha => (r a ha).le) (h.mono fun a ha => (r a ha).ge)

theorem mono (t : Trial α) (h : ∀ a, f a ≤ g a) : t.avg f ≤ t.avg g :=
  (t.all_of_forall h).avg_le

theorem congr (t : Trial α) (h : ∀ a, f a = g a) : t.avg f = t.avg g :=
  congrArg t.avg (funext h)

theorem All.upper {c : ℝ} (h : t.All P) (r : ∀ a, P a → f a ≤ c) : t.avg f ≤ c :=
  (h.mono (g := fun _ => c) r).trans_eq (t.avg_const c)

theorem All.lower {c : ℝ} (h : t.All P) (r : ∀ a, P a → c ≤ f a) : c ≤ t.avg f :=
  (t.avg_const c).symm.trans_le (h.mono (f := fun _ => c) r)

end Trial
end Cheeger.Speed
