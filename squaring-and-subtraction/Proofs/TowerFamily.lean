module

public import Proofs.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Any fixed finite list of intermediate register references may be retained. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)}


def bounded (I : Type) : Subring (I → ℤ) where
  carrier := {z | ∃ d : ℕ, ∀ i, mag z i ≤ d}
  zero_mem' := ⟨0,fun _ => le_rfl⟩
  one_mem' := ⟨1,fun _ => le_rfl⟩
  add_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hc i) (hd i))⟩
  mul_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d,fun i => (Int.natAbs_mul _ _).le.trans (Nat.mul_le_mul (hc i) (hd i))⟩
  neg_mem' := by
    rintro a ⟨c,hc⟩
    exact ⟨c,fun i => by simpa [mag] using hc i⟩

theorem simultaneous_small (L : List (I → ℤ)) (h : ∀ x∈L,x∈bounded I) :
    ∃ k : ℕ, ∀ i,Holds L i (Set.Iic (k+1)) := by
  induction L with
  | nil => exact ⟨0,fun _ => by simp [Holds]⟩
  | cons x L ih =>
    obtain ⟨k,hk⟩ := ih (fun y hy => h _ (by simp [hy]))
    obtain ⟨c,hc⟩ := h x (by simp)
    refine ⟨k+c,?_⟩
    intro i y hy
    change mag y i ≤ k+c+1
    rcases List.mem_cons.mp hy with rfl|e
    · have := hc i;omega
    have hh : mag y i ≤ k+1 := hk i y e
    omega

theorem initial (r : I → ℕ) : Regular r (fun _ => 2) (bounded I) := by
  refine ⟨fun _ => le_rfl,⟨2,fun _ => le_rfl⟩,fun z hz => ⟨1,hz⟩,?_,?_⟩
  · rintro z ⟨k,hk⟩
    exact ⟨k,fun i => (hk i).trans (Nat.lt_two_pow_self (n:=k)).le⟩
  intro L hL
  obtain ⟨k,hk⟩ := simultaneous_small L hL
  exact ⟨k,fun i => ⟨k,by omega,_,Bag.small k,Nat.zero_le _,hk i⟩⟩

theorem Regular.mono (h : Regular r M R) (hu : r ≤ u) : Regular u M R :=
  ⟨h.large,h.base,h.masks,h.size,h.cost.mono hu⟩

theorem Regular.rebase (hr : Regular r M R) (hu : M ≤ u) (hx : lift u ∈ R) :
    Regular r u R := by
  refine ⟨fun i => (hr.large i).trans (hu i),hx,hr.masks,?_,hr.cost⟩
  intro z hz
  obtain ⟨d,hd⟩ := hr.size _ hz
  exact ⟨d,fun i => (hd i).trans (Nat.pow_le_pow_left (hu i) _)⟩

theorem tall_sub (M : I → ℕ) (hu : u ≤ v) :
    tall (tall M u) (fun i => v i-u i) = tall M v := by
  ext i;unfold tall
  rw [←pow_mul,←pow_add,Nat.add_sub_of_le (hu i)]

theorem multiple (hr : Regular r M R) (v : I → ℕ)
    (L : List (I → ℕ)) (hl : ∀ u ∈ L, u ≤ v) :
    ∃ T : Subring (I → ℤ), R ≤ T ∧ Regular (r+v) (tall M v) T ∧
      ∀ u ∈ L,lift (tall M u) ∈ T := by
  generalize he : L.length = n
  induction n using Nat.strong_induction_on generalizing R M v r L with
  | h n ih =>
    have ih := fun (l : List (I → ℕ)) (h : l.length < n) {R M r} (hR : Regular r M R) (v : I → ℕ) (hL : ∀ u ∈ l, u ≤ v) => ih l.length h hR v l hL rfl
    cases L with
    | nil =>
      obtain ⟨T,he,ht⟩ := extend hr v
      exact ⟨T,he,ht,by simp⟩
    | cons u L =>
      let a (w : I → ℕ) : I → ℕ := fun i => min (w i) (u i)
      let b (w : I → ℕ) : I → ℕ := fun i => w i-u i
      have hu := hl u (by simp)
      obtain ⟨U,hu',hU,ea⟩ := ih (L.map a) (by simp at he ⊢;omega) hr u
        (by intro w hw;obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw;exact fun _ => min_le_right _ _)
      obtain ⟨T,ht',ht,eb⟩ := ih (L.map b) (by simp at he ⊢;omega) hU (b v)
        (by intro w hw;obtain ⟨w,hlw,rfl⟩ := List.mem_map.mp hw
            exact fun i => Nat.sub_le_sub_right (hl w (by simp [hlw]) i) _)
      rw [show tall (tall M u) (b v) = tall M v from tall_sub _ hu,
        show r+u+b v = r+v by ext i; rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,add_assoc,Nat.add_sub_of_le (hu i)]] at ht
      refine ⟨T,hu'.trans ht',ht,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ht' hU.base
      apply ht.select (ht' (ea (a w) (List.mem_map.mpr ⟨w,hw,rfl⟩)))
        (eb (b w) (List.mem_map.mpr ⟨w,hw,rfl⟩))
      intro i
      rcases le_total (w i) (u i) with h|h
      · left;simp [tall,lift,a,min_eq_left h]
      right;simp [tall,lift,b,←pow_mul,←pow_add,Nat.add_sub_of_le h]

end AMC.Simulation
