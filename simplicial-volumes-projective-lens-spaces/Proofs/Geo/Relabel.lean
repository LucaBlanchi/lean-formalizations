module

public import Proofs.Geo.Monotone

/-! Finite relabellings preserving bar boundaries and top tests. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {d : ℕ} [NeZero d] {S : Set (ZMod r)} {μ : ZMod r → ZMod d}

structure Relabel (p : ℕ) (S : Set (ZMod r)) (μ : ZMod r → ZMod d) : Prop where
  residues : ∀ a ∈ S, ((μ a).val : ZMod p) = (a.val : ZMod p)
  sums : ∀ a ∈ S, ∀ b ∈ S, μ (a+b) = μ a + μ b
  carries : ∀ a ∈ S, ∀ b ∈ S, digit (μ a) (μ b) = digit a b

namespace Relabel
omit [Fact p.Prime] [NeZero r] [NeZero d] in
lemma rest (h : Relabel p S μ) (f : Word (ZMod d) → A)
    (w : Word (ZMod r)) (g : ∀ a ∈ w, a ∈ S) :
    signedRest f (w.map μ) = signedRest (f ∘ List.map μ) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have t := ih (fun z => f (μ a :: z)) (fun x e => g x (List.mem_cons_of_mem _ e))
      simp only [List.map_cons,signedRest,Function.comp_apply,h.sums a (g _ (by simp))
        b (g _ (by simp)),List.map_cons]
      exact congrArg (_ - ·) t

omit [Fact p.Prime] [NeZero r] [NeZero d] in
lemma boundary (h : Relabel p S μ) (f : Word (ZMod d) → A)
    (w : Word (ZMod r)) (g : ∀ a ∈ w, a ∈ S) :
    signed f (w.map μ) = signed (f ∘ List.map μ) w := by
  simp [signed,h.rest f w g]

omit [NeZero r] [NeZero d] in
lemma test (l : Local A p) (h : Relabel p S μ) (e : Fin k → Bool)
    (w : Word (ZMod r)) (g : ∀ a ∈ w, a ∈ S) :
    l.ρ (tests e (w.map μ)) = l.ρ (tests e w) := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons a w => simpa only [List.map_cons,tests,map_natCast] using h.residues a (g _ (by simp))
  | succ k ih =>
    match w with
    | [] => rfl
    | [_] => rfl
    | a::b::w =>
      have t := ih (e ∘ Fin.succ) w (fun x u => g x (by simp [u]))
      simp only [tests,List.map_cons,front,map_mul,t,tile,h.carries a (g _ (by simp))
        b (g _ (by simp))]

omit [NeZero r] [NeZero d] in
lemma preserves (l : Local A p) (h : Relabel p S μ) {s : Finset ι}
    {v : ι → A} {w : ι → Word (ZMod r)} (q : Presented s v w k)
    (g : ∀ i ∈ s, ∀ a ∈ w i, a ∈ S) :
    Presented s v (fun i => (w i).map μ) k := by
  refine ⟨fun i e => (List.length_map μ).trans (q.degree i e),fun f => ?_,l.detects _ ?_⟩
  · rw [←q.closed (f ∘ List.map μ)]
    exact sum_congr rfl fun i e => congrArg (v i * ·) (h.boundary f _ (g _ e))
  have t := (q.detects.map l.ρ).ne_zero
  apply ne_of_eq_of_ne _ t
  rw [dataValue,dataValue,map_sum,map_sum]
  apply sum_congr rfl
  intro i e
  rw [map_mul,map_mul,h.test l _ _ (g _ e)]

end Relabel

end CyclicBar.Geo
