module

public import Proofs.Cross.Fee

/-! A grid path reindexes a pair of singular simplices. -/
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


def grid (x : Sing X m) (y : Sing Y n) (v : Fin i → Fin m × Fin n) : Sing (X × Y) i :=
  ⟨fun z => (x (reindex (Prod.fst ∘ v) z),y (reindex (Prod.snd ∘ v) z)),by fun_prop⟩

lemma grid_comp (x : Sing X m) (y : Sing Y n) (v : Fin i → Fin m × Fin n) (u : Fin j → Fin i) :
    (grid x y v).comp (reindex u) = grid x y (v ∘ u) := by
  apply ContinuousMap.ext
  intro z
  simp only [grid,ContinuousMap.comp_apply,ContinuousMap.coe_mk,restrict_eq,Function.comp_assoc]

def land (d : ℕ) (x : Sing X m) (y : Sing Y n) (w : List (Fin m × Fin n)) :
    Sc A (X × Y) d :=
  if e : w.length = d then cell (grid x y (w.get ∘ Fin.cast e.symm)) else 0

lemma land_fn (x : Sing X m) (y : Sing Y n) (v : Fin i → Fin m × Fin n) :
    land (A:=A) i x y (List.ofFn v) = cell (grid x y v) := by
  rw [land,dite_eq_left (List.length_ofFn)]
  apply congrArg cell
  apply congrArg (grid x y)
  funext j
  simp

lemma of_length {w : List α} (e : w.length = i) : ∃ v : Fin i → α, w = List.ofFn v := by
  subst i
  exact ⟨w.get,(List.ofFn_get _).symm⟩

lemma twist_smul {M : Type} [AddCommGroup M] [Module A M] (n : ℕ) (x : M) :
    twist n x = (-1:A)^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [twist_succ,ih,pow_succ,mul_neg_one,neg_smul]

lemma bd_land (x : Sing X m) (y : Sing Y n) (w : List (Fin m × Fin n))
    (e : w.length = i+1) : bd (land (A:=A) (i+1) x y w) = alt (land i x y) w := by
  obtain ⟨v,rfl⟩ := of_length e
  rw [land_fn,bd_cell,alt_fn]
  apply sum_congr rfl
  intro a _
  rw [land_fn,twist_smul (A:=A),face,grid_comp]

lemma land_l (x : Sing X m) (y : Sing Y n) (u : Fin j → Fin m)
    (w : List (Fin j × Fin n)) :
    land (A:=A) i x y (w.map (Prod.map u id)) = land i (x.comp (reindex u)) y w := by
  by_cases e : w.length = i
  · obtain ⟨v,rfl⟩ := of_length e
    rw [List.map_ofFn,land_fn,land_fn]
    apply congrArg cell
    apply ContinuousMap.ext
    intro z
    simp only [grid,ContinuousMap.comp_apply,ContinuousMap.coe_mk,restrict_eq]
    rfl
  simp [land,e]

lemma land_r (x : Sing X m) (y : Sing Y n) (u : Fin j → Fin n)
    (w : List (Fin m × Fin j)) :
    land (A:=A) i x y (w.map (Prod.map id u)) = land i x (y.comp (reindex u)) w := by
  by_cases e : w.length = i
  · obtain ⟨v,rfl⟩ := of_length e
    rw [List.map_ofFn,land_fn,land_fn]
    apply congrArg cell
    apply ContinuousMap.ext
    intro z
    simp only [grid,ContinuousMap.comp_apply,ContinuousMap.coe_mk,restrict_eq]
    rfl
  simp [land,e]

end Stair

end CyclicBar.Geo
