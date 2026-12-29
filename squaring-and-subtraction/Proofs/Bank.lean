module

public import Proofs.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simulating finitely many requested register values simultaneously. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)} {Y G : I → ℕ} {S T : Set ℕ} {L : List (I → ℤ)}


def mag (x : I → ℤ) := fun i => (x i).natAbs
def lift (u : I → ℕ) := fun i => (u i : ℤ)
def tall (M u : I → ℕ) := fun i => M i^(2^u i)
def baseAt (M u : I → ℕ) (d : ℕ) := fun i => M i^(2^min (u i) d)
def rest (M u : I → ℕ) (d : ℕ) := fun i => tall M u i - baseAt M u d i

theorem mag_lift (u : I → ℕ) : mag (lift u) = u := by ext;simp [mag,lift]

def Holds (L : List (I → ℤ)) (i : I) (S : Set ℕ) := ∀ x∈L,mag x i∈S

theorem Holds.mono {i : I} (h : Holds L i S) (ht : S ⊆ T) : Holds L i T :=
  fun x hx => ht (h x hx)

def Bank (r : I → ℕ) (R : Subring (I → ℤ)) :=
  ∀ L : List (I → ℤ), (∀ x∈L,x∈R) → ∃ d : ℕ, ∀ i, ∃ t≤3*r i+d, ∃ S, Bag t S ∧ 0∈S ∧ Holds L i S

theorem Bank.mono (h : Bank r R) (hu : r ≤ u) : Bank u R := by
  intro L hl
  obtain ⟨d,h⟩ := h L hl
  refine ⟨d,fun i => ?_⟩
  obtain ⟨t,ht,hh⟩ := h i
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hu i)) d),hh⟩

def Cheap (R : Subring (I → ℤ)) (Y G u : I → ℕ) :=
  ∃ (L : List (I → ℤ)) (d : ℕ), (∀ x∈L,x∈R) ∧ ∀ (i : I) (t : ℕ) (S : Set ℕ),
    Bag t S → 0∈S → Y i∈S → G i∈S → Holds L i S →
      ∃ s≤t+d,∃ T,S ⊆ T ∧ Bag s T ∧ u i ∈ T

theorem Cheap.forward (hh : ∀ i (S : Set ℕ),0∈S → Y i∈S → G i∈S → u i∈S) : Cheap R Y G u := by
  refine ⟨[],0,by simp,fun i t S ht h₀ h₁ h₂ _ => ⟨t,le_rfl,S,Set.Subset.rfl,ht,?_⟩⟩
  exact hh _ _ h₀ h₁ h₂

theorem Cheap.old (hx : x∈R) : Cheap R Y G (mag x) := by
  refine ⟨[x],0,by simpa,fun i t S ht _ _ _ hl => ⟨t,le_rfl,S,Set.Subset.rfl,ht,?_⟩⟩
  exact hl _ (by simp)

theorem Cheap.combine {w : I → ℕ} (h : Cheap R Y G u) (k : Cheap R Y G v)
    (e : ∀ i,w i=u i ∨ w i=v i ∨ w i=u i+v i ∨ w i=u i*v i) : Cheap R Y G w := by
  obtain ⟨L,d,hL,h⟩ := h
  obtain ⟨K,f,hK,k⟩ := k
  refine ⟨L++K,d+f+1,?_,?_⟩
  · intro x hx;rcases List.mem_append.mp hx with hx|hx
    · exact hL _ hx
    exact hK _ hx
  intro i t S ht h₀ h₁ h₂ hl
  obtain ⟨s,hs,T,hT,hb,hu⟩ := h i t S ht h₀ h₁ h₂
    (fun x hx => hl _ (List.mem_append.mpr (Or.inl hx)))
  obtain ⟨l,hq,U,hU,hc,hv⟩ := k i s T hb (hT h₀) (hT h₁) (hT h₂)
    (fun x hx => hT (hl _ (List.mem_append.mpr (Or.inr hx))))
  have he := hT.trans hU
  rcases e i with h|h|h
  · exact ⟨l,by omega,U,he,hc,h ▸ hU hu⟩
  · exact ⟨l,by omega,U,he,hc,h ▸ hv⟩
  exact ⟨l+1,by omega,_,fun _ hx => .inr (he hx),hc.new (hU hu) hv _ h,.inl rfl⟩

def Ready (R : Subring (I → ℤ)) (M u v : I → ℕ) :=
  ∀ᶠ d : ℕ in Filter.atTop, Cheap R (tall M u) (rest M u d) v

theorem Ready.old (hx : x∈R) : Ready R M u (mag x) :=
  Filter.Eventually.of_forall fun _ => Cheap.old hx

theorem Ready.zero : Ready R M u (fun _ => 0) :=
  Filter.Eventually.of_forall fun _ => Cheap.forward fun _ _ h _ _ => h

theorem Ready.tower : Ready R M u (tall M u) :=
  Filter.Eventually.of_forall fun _ => Cheap.forward fun _ _ _ h _ => h

theorem Ready.either {w z : I → ℕ} (h : Ready R M u v) (k : Ready R M u w)
    (e : ∀ i,z i=v i ∨ z i=w i) : Ready R M u z := by
  filter_upwards [h,k] with d hd he
  exact hd.combine he fun i => (e i).imp_right Or.inl

theorem Ready.add {w : I → ℕ} (h : Ready R M u v) (k : Ready R M u w) :
    Ready R M u (fun i => v i+w i) := by
  filter_upwards [h,k] with d hd he
  exact hd.combine he fun _ => .inr (.inr (.inl rfl))

theorem Ready.mul {w : I → ℕ} (h : Ready R M u v) (k : Ready R M u w) :
    Ready R M u (fun i => v i*w i) := by
  filter_upwards [h,k] with d hd he
  exact hd.combine he fun _ => .inr (.inr (.inr rfl))

end AMC.Simulation
