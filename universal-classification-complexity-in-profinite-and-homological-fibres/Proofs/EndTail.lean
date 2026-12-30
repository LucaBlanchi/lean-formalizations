module

public import Proofs.Farber

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
def OneEnd (G : Type) [Group G] :=
  ∀ s : G → Prop, (∀ a, {g | ¬ (s g ↔ s (g*a))}.Finite) →
    ∃ c : Prop, {g | ¬ (s g ↔ c)}.Finite
open Filter
variable {G : Type} [Group G] {s : G → Prop} {a b : G}

def Escapes (a : G) := Function.Injective (fun n : ℕ => a^n)

def Almost (s : G → Prop) := ∀ a, {g | ¬ (s g ↔ s (g*a))}.Finite

lemma Escapes.shift (ha : Escapes a) (g : G) (l : Set G) (hl : l.Finite) :
    ∀ᶠ n : ℕ in atTop, g*a^n ∉ l := by
  have he : Function.Injective (fun n : ℕ => g*a^n) :=
    fun _ _ e => ha (mul_left_cancel e)
  obtain ⟨k,hk⟩ := (hl.preimage he.injOn).bddAbove
  exact eventually_atTop.2 ⟨k+1,fun n hn e => Nat.not_lt_of_ge (hk e) hn⟩

lemma ray (hs : Almost s) (ha : Escapes a) (g : G) :
    ∃ c : Prop, ∀ᶠ n : ℕ in atTop, s (g*a^n) ↔ c := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ha.shift g _ (hs a))
  refine ⟨s (g*a^k),eventually_atTop.2 ⟨k,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n hn ih =>
    rw [pow_succ,← mul_assoc]
    exact (not_not.mp (hk n hn)).symm.trans ih

lemma ray_agrees (hs : Almost s) (ha : Escapes a)
    {c : G → Prop} (hc : ∀ g, ∀ᶠ n : ℕ in atTop, s (g*a^n) ↔ c g)
    (hab : Commute b a) (g : G) : c (g*b) ↔ c g := by
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hc g).and ((hc (g*b)).and (ha.shift g _ (hs b)))).exists
  rw [mul_assoc,(hab.pow_right n).eq,← mul_assoc] at h₂
  exact h₂.symm.trans ((not_not.mp h₃).symm.trans h₁)

lemma hits
    {c : G → Prop} (hc : ∀ g, ∀ᶠ n : ℕ in atTop, s (g*a^n) ↔ c g)
    (g : G) (hg : ¬ (s g ↔ c g)) : ∃ n : ℕ, ¬ (s (g*a^n) ↔ s (g*a^n*a)) := by
  by_contra! h
  obtain ⟨n,hn⟩ := (hc g).exists
  apply hg
  refine Iff.trans ?_ hn
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc]; exact ih.trans (h n)

end ProfiniteFibres.Tower
