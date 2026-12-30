module

public import Proofs.Geo.Interpolate
public import Proofs.Geo.Relabel

/-! The finite data needed to extrapolate a complete family of labels. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

abbrev Ref (ι : Type) := ι ⊕ ι × ι
abbrev Table (ι : Type) := (Ref ι → Ref ι → Bool) × (ι → ι → Bool)

def addr (x : ι → ZMod r) : Ref ι → ZMod r
  | .inl i => x i
  | .inr (i,j) => x i + x j

def table (x : ι → ZMod r) : Table ι :=
  (fun i j => decide (addr x i = addr x j), fun i j => decide (r ≤ (x i).val+(x j).val))

variable {x : ι → ZMod (p^a)} {y : ι → ZMod (p^b)} {d : ℕ}

omit [Fact p.Prime] in
lemma table_eq (q : table x = table y) (i j : Ref ι) (h : addr y i = addr y j) :
    addr x i = addr x j := by
  have t := congrFun (congrFun (congrArg Prod.fst q) i) j
  simpa [table,h] using t

omit [Fact p.Prime] in
lemma table_digit (q : table x = table y) (i j : ι) : digit (x i) (x j) = digit (y i) (y j) := by
  have t := congrFun (congrFun (congrArg Prod.snd q) i) j
  simp only [table,decide_eq_decide] at t
  unfold digit
  simp only [t]

lemma table_map (q : table x = table y) (f : a < b) (g : b ≤ d) :
    ∃ μ : ZMod (p^b) → ZMod (p^d), Relabel p (Set.range y) μ := by
  obtain ⟨t,h,e⟩ := choose_scale p f g
  have E (w : ZMod (p^b)) : ∃ z : ZMod (p^d), ∀ i : Ref ι, addr y i = w →
      z = interp t (addr x i) (addr y i) := by
    by_cases v : ∃ i, addr y i = w
    · obtain ⟨j,rfl⟩ := v
      exact ⟨interp t (addr x j) (addr y j),fun i s => by rw [table_eq q i j s,s]⟩
    exact ⟨0,fun i s => (v ⟨i,s⟩).elim⟩
  choose μ u using E
  have v (i : ι) : μ (y i) = interp t (x i) (y i) := u _ (.inl i) rfl
  refine ⟨μ,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [v,interp_res h e]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [v,v]
    exact (u _ (.inr (i,j)) rfl).trans (interp_add h _ _ _ _ (table_digit q i j)).1
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [v,v]
    exact (interp_add h _ _ _ _ (table_digit q i j)).2

end CyclicBar.Geo
