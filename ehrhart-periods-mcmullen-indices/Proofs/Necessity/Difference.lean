module
public import Proofs.Profile
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

abbrev Seq := ℤ → ℚ
def Δ (h : ℕ) (f : Seq) : Seq := fun n => f n - f (n-h)
def diff (h k : ℕ) := (Δ h)^[k]

variable {f g : Seq} {D h i j : ℕ}
@[simp] theorem step (h k : ℕ) (f : Seq) (n : ℤ) :
    diff h (k+1) f n = diff h k f n - diff h k f (n-h) :=
  by rw [diff,iterate_succ_apply']; rfl

theorem succ (h k : ℕ) (f : Seq) : diff h (k+1) f = diff h k (Δ h f) :=
  iterate_succ_apply _ _ _

@[simp] theorem init (h : ℕ) (f : Seq) : diff h 0 f = f := rfl
@[simp] theorem diff_zero (h k : ℕ) : diff h k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => ext n; simp [ih]

theorem commute (D i h j : ℕ) (f : Seq) :
    diff D i (diff h j f) = diff h j (diff D i f) := by
  have hc : Function.Commute (Δ D) (Δ h) := by
    intro g
    ext n
    simp only [Δ, sub_right_comm n (D : ℤ) (h : ℤ)]
    ring
  exact ((hc.iterate_left i).iterate_right j) _

theorem diff_sum {α : Type} (s : Finset α) (u : α → Seq) (D i : ℕ) :
    diff D i (∑ a ∈ s,u a) = ∑ a ∈ s,diff D i (u a) := by
  induction i with
  | zero => rfl
  | succ i ih => ext n; simp only [step,ih,sum_apply,sum_sub_distrib]

theorem diff_add (D i : ℕ) (f g : Seq) : diff D i (f+g) = diff D i f + diff D i g := by
  induction i with
  | zero => rfl
  | succ i ih => ext n; simp only [step,ih,Pi.add_apply]; ring

theorem shift_event {P : ℤ → Prop} (hp : ∀ᶠ n in atTop, P n) (h : ℕ) :
    ∀ᶠ n : ℤ in atTop, P (n-h) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  exact eventually_atTop.2 ⟨N+h,fun n hn => hN _ (by omega)⟩

theorem congr (e : f =ᶠ[atTop] g) (D i : ℕ) :
    diff D i f =ᶠ[atTop] diff D i g := by
  induction i with
  | zero => exact e
  | succ i ih =>
    filter_upwards [ih,shift_event ih D] with n a b
    rw [step,step,a,b]

def Ends (f : Seq) := ∀ᶠ n in atTop, f n = 0

theorem Ends.more (hf : Ends f) (D i : ℕ) : Ends (Nec.diff D i f) := by
  have he := congr (show f =ᶠ[atTop] 0 from hf) D i
  rw [diff_zero] at he
  exact he

theorem Ends.next (hf : Ends (diff D i f)) (h : i ≤ j) : Ends (diff D j f) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, diff, iterate_add_apply]
  exact hf.more D r

theorem Ends.sum {α : Type} (s : Finset α) (u : α → Seq) (hu : ∀ a ∈ s, Ends (u a)) :
    Ends (∑ a ∈ s,u a) := by
  unfold Ends at *
  filter_upwards [s.eventually_all.mpr hu] with n hn
  rw [sum_apply]
  exact sum_eq_zero hn

theorem Ends.multiple (hf : Ends (Δ h f)) (k : ℕ) : Ends (Δ (h*k) f) := by
  induction k with
  | zero => simp [Δ,Ends]
  | succ k ih =>
    unfold Ends Δ at *
    filter_upwards [ih,shift_event hf (h*k)] with n a b
    dsimp at a b
    rw [Nat.mul_succ,Nat.cast_add,← sub_sub]
    exact sub_eq_zero.mpr ((sub_eq_zero.mp a).trans (sub_eq_zero.mp b))

theorem Ends.divisor (hd : h ∣ D) (hf : Ends (diff h i f)) : Ends (diff D i f) := by
  induction i generalizing f with
  | zero => exact hf
  | succ i ih =>
    rw [succ]
    apply ih
    rw [show Δ D = diff D 1 by rfl,commute]
    obtain ⟨k,rfl⟩ := hd
    rw [show diff h (i+1) f = Δ h (diff h i f) from iterate_succ_apply' _ _ _] at hf
    exact Ends.multiple (f := diff h i f) (h := h) hf k

end EhrhartCaps.Nec
