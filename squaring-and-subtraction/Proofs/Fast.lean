module

public import Proofs.Obstruction
import Mathlib.Tactic.Linarith

/-! Fixed addition–multiplication expressions cost only a constant beyond an input. -/
@[expose] public section
namespace AMC
open Filter Set Topology

def Fast (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ {a : ℕ → ℕ} {r j : ℕ}, Chain a r → j ≤ r →
    ∃ b l, r ≤ l ∧ l ≤ r+C ∧ Chain b l ∧ (∀ i ≤ r, b i = a i) ∧ b l = f (a j)

variable {f g : ℕ → ℕ}

theorem Fast.one : Fast (fun _ => 1) := by
  refine ⟨1,?_⟩
  intro a r j ha hj
  obtain ⟨b,hb,hba,e⟩ := ha.append (Nat.zero_le _) (Nat.zero_le _) (.inr rfl)
  exact ⟨b,r+1,by omega,le_rfl,hb,hba,by rw [e,ha.1,mul_one]⟩

theorem Fast.id : Fast (fun n => n) := by
  refine ⟨1,?_⟩
  intro a r j ha hj
  obtain ⟨b,hb,hba,e⟩ := ha.append hj (Nat.zero_le _) (.inr rfl)
  exact ⟨b,r+1,by omega,le_rfl,hb,hba,by rw [e,ha.1,mul_one]⟩

theorem Fast.combine (hf : Fast f) (hg : Fast g) (op : ℕ → ℕ → ℕ)
    (ho : ∀ a b, op a b = a + b ∨ op a b = a * b) :
    Fast (fun n => op (f n) (g n)) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D+1,?_⟩
  intro a r j ha hj
  obtain ⟨b,l,hrl,hl,hb,hba,eb⟩ := hC ha hj
  obtain ⟨c,m,hlm,hm,hc,hcb,ec⟩ := hD hb (show j ≤ l by omega)
  obtain ⟨d,hd,hdc,ed⟩ := hc.append (show l ≤ m by omega) (le_refl m) (ho _ _)
  exact ⟨d,m+1,by omega,by omega,hd,fun i hi => by rw [hdc i (by omega),hcb i (by omega),hba _ hi],
    by rw [ed,hcb l le_rfl,eb,ec,hba _ hj]⟩

theorem Fast.add (hf : Fast f) (hg : Fast g) : Fast (fun n => f n + g n) :=
  hf.combine hg (· + ·) (fun _ _ => .inl rfl)

theorem Fast.mul (hf : Fast f) (hg : Fast g) : Fast (fun n => f n * g n) :=
  hf.combine hg (· * ·) (fun _ _ => .inr rfl)

theorem Fast.pow (hf : Fast f) (j : ℕ) : Fast (fun n => (f n)^j) := by
  induction j with
  | zero => simpa using Fast.one
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem Fast.const (m : ℕ) (hm : 0 < m) : Fast (fun _ => m) := by
  induction m, hm using Nat.le_induction with
  | base => exact Fast.one
  | succ m _ ih => exact ih.add Fast.one

theorem tower_reaches (t : ℕ) : Reaches (tower t) (1+t) :=
  ((show Reaches 1 0 from ⟨fun _ => 1,⟨rfl,by simp⟩,rfl⟩).next).squares t

theorem Fast.bound (hf : Fast f) : ∃ C : ℕ, ∀ t : ℕ, length (f (tower t)) ≤ t+C := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C+1,fun t => ?_⟩
  obtain ⟨a,ha,e⟩ := tower_reaches t
  obtain ⟨b,l,hrl,hl,hb,_,he⟩ := hC ha (le_refl _)
  have hr : Reaches (f (tower t)) l := ⟨_,hb,he.trans (congrArg f e)⟩
  exact hr.le.trans (by omega)

theorem fast_expanded : Fast (fun x => 1 + 4*x + 2*x^2 + 11*x^4 + 2*x^6 + 4*x^7 + x^8) := by
  have q := (Fast.const 4 (by decide)).mul Fast.id
  have p := (Fast.const 2 (by decide)).mul (Fast.id.pow 2)
  have l := (Fast.const 11 (by decide)).mul (Fast.id.pow 4)
  have u := (Fast.const 2 (by decide)).mul (Fast.id.pow 6)
  have v := (Fast.const 4 (by decide)).mul (Fast.id.pow 7)
  exact (((((Fast.one.add q).add p).add l).add u).add v).add (Fast.id.pow 8)

theorem fast_square : ∃ C : ℕ, ∀ t : ℕ, length (quartic 1 (tower t)^2) ≤ t+C := by
  obtain ⟨C,hC⟩ := fast_expanded.bound
  exact ⟨C,fun t => by rw [quartic_square (tower_big t)]; exact hC t⟩

theorem quartic_gap (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, length (quartic 1 (tower t)^2) + g < length (quartic 1 (tower t)) := by
  obtain ⟨C,hC⟩ := fast_square
  filter_upwards [quartic_diverges (Or.inl rfl) (C+g)] with t ht
  exact (Nat.add_le_add_right (hC t) _).trans_lt (by rwa [add_assoc])

theorem fast_seven : ∃ C : ℕ, ∀ t : ℕ, length (quartic 2 (tower t)^2) ≤ t+C := by
  have q := (Fast.const 32 (by decide)).mul Fast.id
  have p := (Fast.const 28 (by decide)).mul (Fast.id.pow 4)
  have l := (Fast.const 4 (by decide)).mul (Fast.id.pow 7)
  obtain ⟨C,hC⟩ := (((((Fast.const 16 (by decide)).add q).add p).add l).add (Fast.id.pow 8)).bound
  exact ⟨C,fun t => by rw [seven_square (tower_big t)]; exact hC t⟩

theorem seven_gap (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, length (quartic 2 (tower t)^2) + g < length (quartic 2 (tower t)) := by
  obtain ⟨C,hC⟩ := fast_seven
  filter_upwards [quartic_diverges (Or.inr rfl) (C+g)] with t ht
  exact (Nat.add_le_add_right (hC t) _).trans_lt (by rwa [add_assoc])

end AMC
