module

public import Proofs.Cross.ProbeCap

/-! Alternating deletion operators on lists of vertices. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Stair
variable {α β D E : Type} [AddCommGroup D] [AddCommGroup E]


def twist (n : ℕ) (u : D) : D := (-1:ℤ)^n • u

@[simp] lemma twist_zero (x : D) : twist 0 x = x := by simp [twist]
@[simp] lemma twist_nil (n : ℕ) : twist n (0:D) = 0 := by simp [twist]
lemma twist_succ (n : ℕ) (x : D) : twist (n+1) x = -twist n x := by
  simp [twist,pow_succ]
lemma twist_twice (n : ℕ) (x : D) : twist n (twist n x) = x := by
  rw [twist,twist,smul_smul,sign_sq,one_smul]
lemma twist_add (n : ℕ) (x y : D) : twist n (x+y) = twist n x + twist n y := smul_add _ _ _
lemma twist_sub (n : ℕ) (x y : D) : twist n (x-y) = twist n x - twist n y := smul_sub _ _ _
lemma twist_neg (n : ℕ) (x : D) : twist n (-x) = - twist n x := smul_neg _ _

def alt (f : List α → D) : List α → D
  | [] => 0
  | x::xs => f xs - alt (fun u => f (x::u)) xs

lemma alt_eq (f g : List α → D) (v : List α)
    (e : ∀ w, w.length + 1 = v.length → f w = g w) : alt f v = alt g v := by
  induction v generalizing f g with
  | nil => rfl
  | cons x v ih =>
    rw [alt,alt,e _ rfl]
    exact congrArg (_ - ·) (ih _ _ fun w h => e _ (by simp [h]))

lemma alt_add (f g : List α → D) (v : List α) :
    alt (fun w => f w + g w) v = alt f v + alt g v := by
  induction v generalizing f g with
  | nil => simp [alt]
  | cons x v ih =>
    rw [alt,alt,alt,ih (fun u => f (x::u)) (fun u => g (x::u))]
    abel

lemma alt_twist (f : List α → D) (n : ℕ) (v : List α) :
    alt (fun w => twist n (f w)) v = twist n (alt f v) := by
  induction v generalizing f with
  | nil => simp [alt]
  | cons x v ih => rw [alt,alt,ih (fun u => f (x::u)),twist_sub]

lemma alt_map (f : List β → D) (h : α → β) (v : List α) :
    alt f (v.map h) = alt (fun u => f (u.map h)) v := by
  induction v generalizing f with
  | nil => rfl
  | cons x v ih =>
    simp only [List.map_cons,alt]
    exact congrArg (_ - ·) (ih (fun u => f (h x::u)))

lemma alt_vanish (v : List α) : alt (fun _ => (0:D)) v = 0 := by
  induction v with
  | nil => rfl
  | cons _ _ ih => rw [alt,ih,sub_zero]

lemma alt_fn (f : List α → D) (v : Fin (n+1) → α) :
    alt f (List.ofFn v) = ∑ i : Fin (n+1), twist i.val (f (List.ofFn (v ∘ i.succAbove))) := by
  induction n generalizing f with
  | zero =>
    rw [List.ofFn_succ,alt,Fin.sum_univ_one]
    simp [alt]
  | succ n ih =>
    rw [List.ofFn_succ,alt,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,twist_zero,Fin.succAbove_zero,Fin.val_succ,twist_succ,sum_neg_distrib,
      sub_eq_add_neg]
    congr 2
    apply sum_congr rfl
    intro i _
    rw [List.ofFn_succ (f:=v ∘ i.succ.succAbove),Function.comp_apply,zero_face]
    have e : (v ∘ i.succ.succAbove) ∘ Fin.succ = (v ∘ Fin.succ) ∘ i.succAbove := by
      rw [Function.comp_assoc,tail_face]
      rfl
    exact congrArg (fun u => twist i.val (f (v 0 :: List.ofFn u))) e.symm

end Stair

end CyclicBar.Geo
