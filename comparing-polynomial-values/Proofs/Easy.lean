module

public import Proofs.Recover
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Accounting for the shared tower in a multiscale construction. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Finset

/-- Zero registers are omitted. Every other value can be appended after
any partial computation containing the tower up through time t. -/
def Easy (t H : ℕ) (x : ℤ) := x = 0 ∨
  ∀ a r, Chain a r → (∀ j ≤ t, Holds a r (tower j)) →
    ∃ b l, r ≤ l ∧ l ≤ r+H ∧ Chain b l ∧ (∀ i ≤ r, b i = a i) ∧ Holds b l x.toNat ∧ 0 < x

variable {t s H K : ℕ} {x y : ℤ}

lemma Easy.mono (h : Easy t H x) (ht : t ≤ s) (hk : H ≤ K) : Easy s K x := by
  rcases h with z|h
  · exact .inl z
  right
  intro a r ha hold
  obtain ⟨b,l,e,f,u,v,w⟩ := h a r ha (fun _ hj => hold _ (hj.trans ht))
  exact ⟨b,l,e,by omega,u,v,w⟩

lemma Easy.zero (t H : ℕ) : Easy t H 0 := .inl rfl

lemma Easy.one (t H : ℕ) : Easy t H 1 := by
  right
  intro a r ha _
  exact ⟨a,r,le_rfl,by omega,ha,fun _ _ => rfl,⟨0,by omega,ha.1⟩,by norm_num⟩

lemma Easy.stage (t H : ℕ) : Easy t H (tower t : ℤ) := by
  right
  intro a r ha hold
  exact ⟨a,r,le_rfl,by omega,ha,fun _ _ => rfl,by simpa using hold t le_rfl,
    by have := tower_big t; omega⟩

lemma Easy.add_mul (hx : Easy t H x) (hy : Easy t K y) :
    Easy t (H+K+1) (x+y) ∧ Easy t (H+K+1) (x*y) := by
  rcases hx with rfl|hx
  · simpa only [zero_add,zero_mul] using And.intro (hy.mono le_rfl (show K ≤ H+K+1 by omega))
      (Easy.zero t (H+K+1))
  rcases hy with rfl|hy
  · simpa only [add_zero,mul_zero] using And.intro
      ((show Easy t H x from .inr hx).mono le_rfl (show H ≤ H+K+1 by omega)) (Easy.zero t (H+K+1))
  constructor <;> right <;> intro a r ha hold <;>
    obtain ⟨b,l,e,f,u,v,⟨i,hi,ei⟩,x0⟩ := hx a r ha hold <;>
    obtain ⟨c,m,g,h,w,z,⟨j,hj,ej⟩,y0⟩ := hy b l u (fun _ ht => (hold _ ht).extend e v)
  · obtain ⟨d,k,kc,eq⟩ := w.append (hi.trans g) hj (.inl rfl)
    exact ⟨d,m+1,by omega,by omega,k,fun n hn => by rw [kc n (by omega),z n (by omega),v _ hn],
      ⟨m+1,le_rfl,by rw [eq,z _ hi,ei,ej]; omega⟩,by omega⟩
  obtain ⟨d,k,kc,eq⟩ := w.append (hi.trans g) hj (.inr rfl)
  exact ⟨d,m+1,by omega,by omega,k,fun n hn => by rw [kc n (by omega),z n (by omega),v _ hn],
    ⟨m+1,le_rfl,by rw [eq,z _ hi,ei,ej,Int.toNat_mul x0.le y0.le]⟩,mul_pos x0 y0⟩

lemma Easy.add (hx : Easy t H x) (hy : Easy t K y) : Easy t (H+K+1) (x+y) :=
  (hx.add_mul hy).1

lemma Easy.mul (hx : Easy t H x) (hy : Easy t K y) : Easy t (H+K+1) (x*y) :=
  (hx.add_mul hy).2

lemma Easy.nat (n t : ℕ) : Easy t n (n:ℤ) := by
  induction n with
  | zero => exact Easy.zero _ _
  | succ n ih => simpa only [Nat.cast_succ] using ih.add (Easy.one t 0)

lemma Easy.pos {n : ℕ} (h : Easy t H n) (hn : 0 < n) :
    ∀ a r, Chain a r → (∀ j ≤ t, Holds a r (tower j)) →
    ∃ b l, r ≤ l ∧ l ≤ r+H ∧ Chain b l ∧ (∀ i ≤ r, b i = a i) ∧ Holds b l n := by
  intro a r ha hold
  rcases h with h|h
  · omega
  obtain ⟨b,l,hl,hr,u,v,z,_⟩ := h a r ha hold
  exact ⟨b,l,hl,hr,u,v,by simpa using z⟩

variable {ι : Type} (time : ι → ℕ)

/-- Families of nonnegative integers computable with uniformly bounded
overhead from the available tower. An algebraic device for obtaining the
uniform constants before choosing the scales. -/
def cheap : Subsemiring (ι → ℤ) where
  carrier := {x | ∃ H, ∀ i, Easy (time i) H (x i)}
  zero_mem' := ⟨0,fun _ => Easy.zero _ _⟩
  one_mem' := ⟨0,fun _ => Easy.one _ _⟩
  add_mem' := by
    rintro f g ⟨h,hf⟩ ⟨k,hg⟩
    exact ⟨_,fun i => (hf i).add (hg i)⟩
  mul_mem' := by
    rintro f g ⟨h,hf⟩ ⟨k,hg⟩
    exact ⟨_,fun i => (hf i).mul (hg i)⟩

lemma stage_mem : (fun i => (tower (time i):ℤ)) ∈ cheap time :=
  ⟨0,fun _ => Easy.stage _ _⟩

lemma uniform_budget {α : Type} (A : Finset α) (f : α → ι → ℤ)
    (h : ∀ a ∈ A, f a ∈ cheap time) :
    ∃ H, ∀ i, ∀ a ∈ A, Easy (time i) H (f a i) := by
  classical
  have B (a : α) : ∃ K, a ∈ A → ∀ i, Easy (time i) K (f a i) := by
    by_cases ha : a ∈ A
    · obtain ⟨K,e⟩ := h a ha
      exact ⟨K,fun _ => e⟩
    exact ⟨0,fun e => False.elim (ha e)⟩
  choose K k using B
  exact ⟨A.sup K,fun i a ha => (k a ha i).mono le_rfl (le_sup ha)⟩

end PolyPowers
